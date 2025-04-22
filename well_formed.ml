open Exprs
open Errors
open Phases
open Types
open Utils

let rec get_names bind =
  match bind with
  | BBlank _ -> []
  | BName (name, _, source) -> [(name, source)]
  | BTuple (binds, _) -> List.concat (List.map get_names binds)
;;

let get_name_binds binds = List.concat (List.map get_names binds)

let get_bind (binding : 'a binding) =
  let bind, _, _ = binding in
  bind
;;

let out_of_bounds_num n = n > Int64.div Int64.max_int 2L || n < Int64.div Int64.min_int 2L

let check_unique_names names =
  let rec check_unique_names names envt =
    match names with
    | [] -> []
    | (name, source) :: rest ->
        let duplicate_decl =
          if List.mem_assoc name envt then
            [DuplicateId (name, source, find envt name)]
          else
            []
        in
        duplicate_decl @ check_unique_names rest ((name, source) :: envt)
  in
  check_unique_names names []
;;

let find_name name envt if_found if_not_found =
  if
    List.mem name Constants.built_in_functions
    || List.mem name Constants.built_in_helpers
    || List.mem_assoc name envt
  then
    if_found
  else
    if_not_found
;;

let get_bind_loc (bind : sourcespan bind) : sourcespan =
  match bind with
  | BBlank loc -> loc
  | BTuple (_, loc) -> loc
  | BName (_, _, loc) -> loc
;;

let is_lambda expr =
  match expr with
  | ELambda _ -> true
  | _ -> false
;;

let is_bname bind =
  match bind with
  | BName _ -> true
  | _ -> false
;;

let fun_name_and_meta decl =
  let (DFun (fun_name, _, _, _, meta)) = decl in
  (fun_name, meta)
;;

let rec wf_bind type_env bind =
  match bind with
  | BBlank _ -> []
  | BName (_, typ, _) -> wf_type type_env typ
  | BTuple (binds, _) -> List.flatten (List.map (wf_bind type_env) binds)

(* lec rec only alows names for bindings *)
and wf_let bindings body type_env var_env =
  let all_binding_names = get_name_binds (List.map get_bind bindings) in
  let rec wf_let_rec bindings body type_env var_env =
    match bindings with
    | [] -> wf_expr type_env var_env body
    | (bind, expr, _) :: rest ->
        wf_expr type_env var_env expr @ wf_let_rec rest body type_env (get_names bind @ var_env)
  in
  check_unique_names all_binding_names @ wf_let_rec bindings body type_env var_env

(* returns a list of errors from letrec exprs. we think that the parser should prevent 
   letrecs from accepting _ and tuples as names *)
and wf_letrec bindings body type_env var_env =
  let get_bind_name (bind : sourcespan bind) : string =
    match bind with
    | BBlank _ -> raise (InternalCompilerError "BBlank does not have a name")
    | BTuple _ -> raise (InternalCompilerError "BTuple does not have a name")
    | BName (name, _, _) -> name
  in
  let get_name_source_pairs binds =
    let bnames = List.filter is_bname binds in
    let locs = List.map get_bind_loc bnames in
    let names = List.map get_bind_name bnames in
    List.combine names locs
  in
  let get_unique_name_errs binds = check_unique_names (get_name_source_pairs binds) in
  let bind_type_errs binding =
    match binding with
    | BName _, ELambda _, _ -> []
    | BName (name, _, _), _, source -> [ShouldBeFunction (name, source)]
    | bind, _, _ -> [LetRecNonFunction (bind, get_bind_loc bind)]
  in
  let binds = List.map (fun (bind, _, _) -> bind) bindings in
  let exprs = List.map (fun (_, expr, _) -> expr) bindings in
  let updated_env = get_name_source_pairs binds @ var_env in
  let wf_letrec_expr = wf_expr type_env updated_env in
  get_unique_name_errs binds
  @ List.concat (List.map (wf_bind type_env) binds)
  @ List.concat (List.map bind_type_errs bindings)
  @ List.concat (List.map wf_letrec_expr exprs)
  @ wf_letrec_expr body

and wf_type names (typ : typ) =
  match typ with
  | TyNil | TyInt | TyBool | TyAny | TyVar _ | TyBlank -> []
  | TyName name ->
      if List.mem_assoc name names then
        []
      else
        (* TODO ADD GOOD ERROR *)
        [InternalCompilerError (Printf.sprintf "Type %s does not exist" name)]
  | TyTup types -> List.flatten (List.map (wf_type names) types)
  | TyArr (args, out) -> List.flatten (List.map (wf_type names) (out :: args))
  | TyApp (app, types_to_app) -> List.flatten (List.map (wf_type names) (app :: types_to_app))
  | TyUnion (name, variants) ->
      raise
        (InternalCompilerError
           "Union types should be constructed from within the compiler, not parsed" )

and wf_variant names (variant : string * typ * sourcespan) =
  let variant_name, typ, _ = variant in
  let duplicate_variant_name =
    if List.mem_assoc variant_name names then
      (* ADD GOOD DUPLICATE TYPE ERROR *)
      [InternalCompilerError "DUPLICATED VARIANT NAME"]
    else
      []
  in
  duplicate_variant_name @ wf_type names typ

and wf_variants names variants =
  match variants with
  | [] -> (names, [])
  | (name, typ, source) :: rest ->
      let errs = wf_variant names (name, typ, source) in
      let names' = (name, source) :: names in
      let names'', errs2 = wf_variants names' rest in
      (names'', errs @ errs2)

and wf_typedef names (typ : string * (string * typ * sourcespan) list * sourcespan) =
  let _, variants, _ = typ in
  wf_variants names variants

and wf_typedef_group names (typedef : 'a typedef) =
  let get_type_names (name, _, source) = (name, source) in
  match typedef with
  | UnionGroup types ->
      let type_names = List.map get_type_names types in
      let names' = type_names @ names in
      List.fold_left
        (fun (names, errs) typedef ->
          let names', errs2 = wf_typedef names typedef in
          (names', errs @ errs2) )
        (names', []) types

and wf_typedef_groups typedefs =
  let names = [] in
  let errs = [] in
  List.fold_left
    (fun (names, errs) typedef_group ->
      let names', errs2 = wf_typedef_group names typedef_group in
      (names', errs @ errs2) )
    (names, errs) typedefs

and wf_expr type_env var_env expr =
  let wf_subEs exprs = List.concat (List.map (fun expr -> wf_expr type_env var_env expr) exprs) in
  let wf_subexpr = wf_expr type_env var_env in
  let wf_exprs exprs = List.concat (List.map wf_subexpr exprs) in
  match expr with
  | ENumber (n, source) ->
      if out_of_bounds_num n then
        [Overflow (n, source)]
      else
        []
  | EId (id, source) -> find_name id var_env [] [UnboundId (id, source)]
  | EBool _ -> []
  | ENil _ -> []
  | ETuple (exprs, _) -> wf_subEs exprs
  | EGetItem (tuple, idx, _) ->
      let sub_errs = wf_subEs [tuple; idx] in
      let is_num_errs =
        match idx with
        | ENumber _ -> []
        | _ -> [InternalCompilerError "ACCESS WITH NON NUMBER LITERAL"]
        (*TODO: Create tuple access with non number error*)
      in
      sub_errs @ is_num_errs
  | ESetItem (tuple, idx, value, _) ->
      let sub_errs = wf_subEs [tuple; idx; value] in
      let is_num_errs =
        match idx with
        | ENumber _ -> []
        | _ -> [InternalCompilerError "ACCESS WITH NON NUMBER LITERAL"]
        (*TODO: Create tuple access with non number error*)
      in
      sub_errs @ is_num_errs
  | EPrim1 (_, expr, _) -> wf_subEs [expr]
  | EPrim2 (_, expr1, expr2, _) -> wf_subEs [expr1; expr2]
  | EIf (cond, thn, els, _) -> wf_subEs [cond; thn; els]
  | ELambda (binds, body, typ, _) ->
      let arg_names = get_name_binds binds in
      let bind_typ_errs = List.flatten (List.map (wf_bind type_env) binds) in
      let out_type_err = wf_type type_env typ in
      check_unique_names arg_names
      @ bind_typ_errs
      @ out_type_err
      @ wf_expr type_env (arg_names @ var_env) body
  | EApp (func, arg_exprs, typs, _, _) ->
      wf_exprs (func :: arg_exprs) @ List.flatten (List.map (wf_type type_env) typs)
  | ESeq (fst, snd, _) -> wf_subEs [fst; snd]
  | ELet (bindings, body, _) -> wf_let bindings body type_env var_env
  | ELetRec (bindings, body, _) -> wf_letrec bindings body type_env var_env
  | EVariant (name, args, _) ->
      let constructor_errs = wf_type type_env (TyName name) in
      let arg_errs = wf_subEs args in
      constructor_errs @ arg_errs
  | EMatch (expr, clauses, _) ->
      let expr_errs = wf_subEs [expr] in
      let get_clause_errs (variant, args, body) =
        let variant_errs = wf_type type_env (TyName variant) in
        let arg_names = get_name_binds args in
        let bind_errs = check_unique_names arg_names in
        let bind_type_errs = List.flatten (List.map (wf_bind type_env) args) in
        variant_errs @ bind_errs @ bind_type_errs @ wf_expr type_env (arg_names @ var_env) body
      in
      let all_clause_errs = List.flatten (List.map get_clause_errs clauses) in
      expr_errs @ all_clause_errs

and wf_decls type_env decls =
  let group_fun_names = List.map fun_name_and_meta decls in
  let wf_decl d =
    let (DFun (name, args, body, out, source)) = d in
    let all_arg_names = (name, source) :: get_name_binds args in
    let bind_type_errs = List.flatten (List.map (wf_bind type_env) args) in
    let out_type_errs = wf_type type_env out in
    check_unique_names all_arg_names
    @ bind_type_errs
    @ out_type_errs
    @ wf_expr type_env (all_arg_names @ group_fun_names) body
  in
  let unique_fun_name_errs = check_unique_names group_fun_names in
  let fun_errs = List.concat (List.map wf_decl decls) in
  unique_fun_name_errs @ fun_errs
;;

let is_well_formed (p : sourcespan program) : sourcespan program fallible =
  let (Program (types, decls, body, _)) = p in
  let type_names, typedef_errs = wf_typedef_groups types in
  let fun_errs = List.concat (List.map (wf_decls type_names) decls) in
  let fun_names = List.map fun_name_and_meta (List.concat decls) in
  let body_errs = wf_expr type_names fun_names body in
  let all_errs = typedef_errs @ fun_errs @ body_errs in
  if all_errs = [] then
    Result.ok p
  else
    Result.Error all_errs
;;

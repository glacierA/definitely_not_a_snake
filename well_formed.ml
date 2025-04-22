open Exprs
open Errors
open Phases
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

(* lec rec only alows names for bindings *)
let rec wf_let bindings body var_env =
  let all_binding_names = get_name_binds (List.map get_bind bindings) in
  let rec wf_let_rec bindings body var_env =
    match bindings with
    | [] -> wf_expr var_env body
    | (bind, expr, _) :: rest ->
        wf_expr var_env expr @ wf_let_rec rest body (get_names bind @ var_env)
  in
  check_unique_names all_binding_names @ wf_let_rec bindings body var_env

(* returns a list of errors from letrec exprs. we think that the parser should prevent 
   letrecs from accepting _ and tuples as names *)
and wf_letrec bindings body env =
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
  let updated_env = get_name_source_pairs binds @ env in
  let wf_letrec_expr = wf_expr updated_env in
  get_unique_name_errs binds
  @ List.concat (List.map bind_type_errs bindings)
  @ List.concat (List.map wf_letrec_expr exprs)
  @ wf_letrec_expr body

and wf_expr var_env expr =
  let wf_subEs exprs = List.concat (List.map (fun expr -> wf_expr var_env expr) exprs) in
  let wf_subexpr = wf_expr var_env in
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
        | ENumber (n, _) -> []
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
  | ELambda (binds, body, _, _) ->
      let arg_names = get_name_binds binds in
      check_unique_names arg_names @ wf_expr (arg_names @ var_env) body
  | EApp (func, arg_exprs, typs, _, _) -> wf_exprs (func :: arg_exprs)
  | ESeq (fst, snd, _) -> wf_subEs [fst; snd]
  | ELet (bindings, body, _) -> wf_let bindings body var_env
  | ELetRec (bindings, body, _) -> wf_letrec bindings body var_env

and wf_decls decls =
  let group_fun_names = List.map fun_name_and_meta decls in
  let wf_decl d =
    let (DFun (name, args, body, _, source)) = d in
    let all_arg_names = (name, source) :: get_name_binds args in
    check_unique_names all_arg_names @ wf_expr (all_arg_names @ group_fun_names) body
  in
  let unique_fun_name_errs = check_unique_names group_fun_names in
  let fun_errs = List.concat (List.map wf_decl decls) in
  unique_fun_name_errs @ fun_errs
;;

let is_well_formed (p : sourcespan program) : sourcespan program fallible =
  let (Program (types, decls, body, _)) = p in
  let fun_errs = List.concat (List.map wf_decls decls) in
  let fun_names = List.map fun_name_and_meta (List.concat decls) in
  let body_errs = wf_expr fun_names body in
  let all_errs = fun_errs @ body_errs in
  if all_errs = [] then
    Result.ok p
  else
    Result.Error all_errs
;;

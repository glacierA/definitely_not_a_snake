(* open Exprs
open Errors
open Phases
open Utils

let rec get_names bind =
  match bind with
  | BBlank _ -> []
  | BName (name, source) -> [(name, source)]
  | BTuple (binds, _) -> List.concat (List.map get_names binds)
;;

let get_name_binds binds = List.concat (List.map get_names binds)

let get_bind (binding : 'a binding) =
  let bind, _, _ = binding in
  bind
;;

let out_of_bounds_num n = n > Int64.div Int64.max_int 2L || n < Int64.div Int64.min_int 2L

let check_unique_name names err_constructor =
  let rec check_unique_name names envt =
    match names with
    | [] -> []
    | (name, source) :: rest ->
        let duplicate_id =
          if List.mem_assoc name envt then
            [err_constructor (name, source, try find envt name with _ -> failwith "ERR 4")]
          else
            []
        in
        duplicate_id @ check_unique_name rest ((name, source) :: envt)
  in
  check_unique_name names []
;;

let check_unique_binds names =
  check_unique_name names (fun (name, new_loc, old_loc) -> DuplicateId (name, new_loc, old_loc))
;;

let check_unique_funs names =
  check_unique_name names (fun (name, new_loc, old_loc) -> DuplicateFun (name, new_loc, old_loc))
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
  | BName (_, loc) -> loc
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
  let (DFun (fun_name, _, _, meta)) = decl in
  (fun_name, meta)
;;

let env_keys e = List.map fst e

(* Scope_info stores the location where something was defined,
   and if it was a function declaration, then its type arity and argument arity *)
type scope_info = sourcespan * int option * int option

(* Prepends a list-like env onto an name_envt *)

let merge_envs list_env1 list_env2 = list_env1 @ list_env2

(* Combines two name_envts into one, preferring the first one *)
let prepend env1 env2 =
  let rec help env1 env2 =
    match env1 with
    | [] -> env2
    | ((k, _) as fst) :: rst ->
        let rst_prepend = help rst env2 in
        if List.mem_assoc k env2 then
          rst_prepend
        else
          fst :: rst_prepend
  in
  help env1 env2
;;

let is_well_formed (p : sourcespan program) : sourcespan program fallible =
  let rec wf_bindings bindings (env : sourcespan name_envt) errs =
    match bindings with
    | [] -> (env, errs)
    | (bind, expr, _) :: rest ->
        let bind_errs = wf_E expr env in
        let new_errs = bind_errs @ errs in
        let bind_names = get_names bind in
        let new_env = bind_names @ env in
        wf_bindings rest new_env new_errs
  and wf_let bindings body env =
    let all_binding_names = get_name_binds (List.map get_bind bindings) in
    let dup_errs = check_unique_binds all_binding_names in
    let new_env, binding_errs = wf_bindings bindings env [] in
    let body_errs = wf_E body new_env in
    dup_errs @ binding_errs @ body_errs
  and wf_letrec bindings body env =
    let get_bind_name (bind : sourcespan bind) : string =
      match bind with
      | BBlank _ -> raise (InternalCompilerError "BBlanks should be filtered out before this")
      | BTuple _ -> raise (InternalCompilerError "BTuples should be filtered out before this")
      | BName (name, _) -> name
    in
    let get_name_source_pairs binds =
      let bnames = List.filter is_bname binds in
      let locs = List.map get_bind_loc bnames in
      let names = List.map get_bind_name bnames in
      List.combine names locs
    in
    let bind_type_errs binding =
      match binding with
      | BName _, ELambda _, _ -> []
      | BName (name, _), _, source -> [ShouldBeFunction (name, source)]
      | bind, _, _ -> [LetRecNonFunction (bind, get_bind_loc bind)]
    in
    let binds = List.map (fun (bind, _, _) -> bind) bindings in
    let exprs = List.map (fun (_, expr, _) -> expr) bindings in
    let updated_env = get_name_source_pairs binds @ env in
    let unique_name_errs = check_unique_binds (get_name_source_pairs binds) in
    let non_lambda_non_name_errs = List.flatten (List.map bind_type_errs bindings) in
    let lambda_errs = List.flatten (List.map (fun expr -> wf_E expr updated_env) exprs) in
    let body_errs = wf_E body updated_env in
    unique_name_errs @ non_lambda_non_name_errs @ lambda_errs @ body_errs
  and wf_E (e : sourcespan expr) (env : sourcespan name_envt) =
    debug_printf "In wf_E: %s\n" (ExtString.String.join ", " (env_keys env));
    match e with
    | ENil _ -> []
    | EBool _ -> []
    | ENumber (n, loc) ->
        if out_of_bounds_num n then
          [Overflow (n, loc)]
        else
          []
    | EId (x, loc) ->
        if
          List.mem_assoc x env
          || List.mem x Constants.built_in_functions
          || List.mem x Constants.built_in_helpers
        then
          []
        else
          [UnboundId (x, loc)]
    | EPrim1 (_, e, _) -> wf_E e env
    | EPrim2 (_, l, r, _) -> wf_E l env @ wf_E r env
    | EIf (c, t, f, _) -> wf_E c env @ wf_E t env @ wf_E f env
    | ELet (bindings, body, _) -> wf_let bindings body env
    | ESeq (e1, e2, _) -> wf_E e1 env @ wf_E e2 env
    | ETuple (es, _) -> List.concat (List.map (fun e -> wf_E e env) es)
    | EGetItem (e, idx, _) -> wf_E e env @ wf_E idx env
    | ESetItem (e, idx, newval, _) -> wf_E e env @ wf_E idx env @ wf_E newval env
    | EApp (func, args, _, _) ->
        let rec_errors = List.concat (List.map (fun e -> wf_E e env) (func :: args)) in
        rec_errors
    | ELetRec (binds, body, _) -> wf_letrec binds body env
    | ELambda (binds, body, _) ->
        let all_binding_names = get_name_binds binds in
        let new_env = all_binding_names @ env in
        let dup_errs = check_unique_binds all_binding_names in
        let body_errs = wf_E body new_env in
        dup_errs @ body_errs
  and wf_D d (env : sourcespan name_envt) =
    match d with
    | DFun (_, args, body, _) ->
        let all_binding_names = get_name_binds args in
        let new_env = all_binding_names @ env in
        let dup_errs = check_unique_binds all_binding_names in
        let body_errs = wf_E body new_env in
        dup_errs @ body_errs
  and wf_G (g : sourcespan decl list) (env : sourcespan name_envt) =
    let fun_names = List.map fun_name_and_meta g in
    let fun_env = fun_names @ env in
    let decl_errs = List.concat (List.map (fun d -> wf_D d fun_env) g) in
    (decl_errs, fun_env)
  and wf_Gs (decl_groups : sourcespan decl list list) =
    let all_decls = List.flatten decl_groups in
    let all_decl_names = List.map fun_name_and_meta all_decls in
    let help_G (env, exns) g =
      let g_exns, funbinds = wf_G g env in
      (funbinds @ env, exns @ g_exns)
    in
    let duplicate_fun_errs = check_unique_funs all_decl_names in
    (* let env, exns = List.fold_left help_G (initial_env, dupe_funbinds all_decls) decls in *)
    List.fold_left help_G ([], duplicate_fun_errs) decl_groups
  in
  match p with
  | Program (decls, body, _) -> (
      (* let initial_env = initial_val_env in
      let initial_env =
        List.fold_left
          (fun env (name, (_, arg_count)) ->
            (name, (dummy_span, Some arg_count, Some arg_count)) :: env )
          initial_fun_env initial_env
      in *)
      let fun_env, fun_errs = wf_Gs decls in
      debug_printf "In wf_P: %s\n" (ExtString.String.join ", " (env_keys fun_env));
      let body_errs = wf_E body fun_env in
      let errs = fun_errs @ body_errs in
      match errs with
      | [] -> Ok p
      | _ -> Error errs )
;; *)

open Exprs
open Errors
open Phases
open Utils

(* let is_well_formed (p : sourcespan program) : sourcespan program fallible =
  let rec wf_E (e : sourcespan expr) (* other parameters may be needed here *) =
    Error [NotYetImplemented "Implement well-formedness checking for expressions"]
  and wf_D (d : sourcespan decl) (* other parameters may be needed here *) =
    Error [NotYetImplemented "Implement well-formedness checking for definitions"]
  in
  match p with
  | Program (decls, body, _) ->
      Error [NotYetImplemented "Implement well-formedness checking for programs"]
;; *)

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
  let (DFun (fun_name, _, _, meta)) = decl in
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
  | EGetItem (tuple, idx, _) -> wf_subEs [tuple; idx]
  | ESetItem (tuple, idx, value, _) -> wf_subEs [tuple; idx; value]
  | EPrim1 (_, expr, _) -> wf_subEs [expr]
  | EPrim2 (_, expr1, expr2, _) -> wf_subEs [expr1; expr2]
  | EIf (cond, thn, els, _) -> wf_subEs [cond; thn; els]
  | ELambda (binds, body, _) ->
      let arg_names = get_name_binds binds in
      check_unique_names arg_names @ wf_expr (arg_names @ var_env) body
  | EApp (func, arg_exprs, _, _) -> wf_exprs (func :: arg_exprs)
  | ESeq (fst, snd, _) -> wf_subEs [fst; snd]
  | ELet (bindings, body, _) -> wf_let bindings body var_env
  | ELetRec (bindings, body, _) -> wf_letrec bindings body var_env

and wf_decls decls =
  let group_fun_names = List.map fun_name_and_meta decls in
  let wf_decl d =
    let (DFun (name, args, body, source)) = d in
    let all_arg_names = (name, source) :: get_name_binds args in
    check_unique_names all_arg_names @ wf_expr (all_arg_names @ group_fun_names) body
  in
  let unique_fun_name_errs = check_unique_names group_fun_names in
  let fun_errs = List.concat (List.map wf_decl decls) in
  unique_fun_name_errs @ fun_errs
;;

let is_well_formed (p : sourcespan program) : sourcespan program fallible =
  let (Program (decls, body, _)) = p in
  let fun_errs = List.concat (List.map wf_decls decls) in
  let fun_names = List.map fun_name_and_meta (List.concat decls) in
  let body_errs = wf_expr fun_names body in
  let all_errs = fun_errs @ body_errs in
  if all_errs = [] then
    Result.ok p
  else
    Result.Error all_errs
;;

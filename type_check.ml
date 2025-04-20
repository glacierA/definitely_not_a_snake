open Exprs
open Phases
open Types

let rec get_names_and_types bind =
  match bind with
  | BBlank _ -> []
  | BName (name, typ, source) -> [(name, typ, source)]
  | BTuple (binds, _) -> List.concat (List.map get_names_and_types binds)
;;

let rec get_type_of_bind bind =
  match bind with
  | BBlank _ -> TyAny
  | BName (_, typ, _) -> typ
  | BTuple (binds, _) -> TyTup (List.map get_type_of_bind binds)
;;

let rec type_check (prog : sourcespan program) : sourcespan program fallible =
  match prog with
  | Program (defns, body, _) -> (
      let type_check_result = type_check_expr [] body TyAny in
      match type_check_result with
      | [] -> Ok prog
      | errs -> Error errs )

and type_check_expr (env : (string * typ) list) (expr : sourcespan expr) (typ : typ) : exn list =
  match (expr, typ) with
  | _, TyBlank -> failwith "Program is not fully annotated, and cannot be typechecked"
  (*   | ESeq of 'a expr * 'a expr * 'a
  | ETuple of 'a expr list * 'a
  | EGetItem of 'a expr * 'a expr * 'a
  | ESetItem of 'a expr * 'a expr * 'a expr * 'a
  | EApp of 'a expr * 'a expr list * call_type * 'a
  | ELambda of 'a bind list * 'a expr * 'a
  | ELetRec of 'a binding list * 'a expr * 'a *)
  | ENumber _, (TyInt | TyAny) -> [] (* by T-Int *)
  | EBool _, (TyBool | TyAny) -> [] (* by T-Bool *)
  | ENil _, (TyNil | TyAny) -> []
  | EId (id, _), typ ->
      let type_of_id =
        try List.assoc id env
        with _ -> raise (Errors.InternalCompilerError (Printf.sprintf "TEMP ERROR: %s" id))
      in
      if typ = TyAny || typ = type_of_id then
        []
      else
        [failwith "THIS SHOULD BE A TYPE ERROR"]
  | EIf (cond, thn, els, _), typ ->
      let cond_errs = type_check_expr env cond TyBool in
      let thn_errs = type_check_expr env thn typ in
      let els_errs = type_check_expr env els typ in
      cond_errs @ thn_errs @ els_errs
  | EPrim1 (Not, e, _), (TyBool | TyAny) -> type_check_expr env e TyBool
  | EPrim1 (PrintStack, e, _), TyVar "$tau1" ->
      type_check_expr env e (TyVar "$tau1") (* COME BCAK TO DO THIS*)
  | EPrim1 ((Add1 | Sub1), e, _), (TyInt | TyAny) -> type_check_expr env e TyInt
  | EPrim1 ((IsBool | IsNum | IsTuple), e, _), TyAny -> type_check_expr env e TyAny
  | EPrim2 (Eq, e1, e2, _), (TyBool | TyAny) ->
      type_check_expr env e1 (TyVar "$tau1") @ type_check_expr env e2 (TyVar "$tau1")
  | EPrim2 ((And | Or), e1, e2, _), (TyBool | TyAny) ->
      type_check_expr env e1 TyBool @ type_check_expr env e2 TyBool
  | EPrim2 ((Plus | Minus | Times), e1, e2, _), (TyInt | TyAny) ->
      type_check_expr env e1 TyInt @ type_check_expr env e2 TyInt
  | EPrim2 ((Less | LessEq | GreaterEq | Greater), e1, e2, _), (TyBool | TyAny) ->
      type_check_expr env e1 TyInt @ type_check_expr env e2 TyInt
  | ELet ([], body, _), typ -> type_check_expr env body typ
  | ELet (first :: rest, body, source), typ ->
      let get_binding_errors (bind, expr, _) =
        let type_of_bind = get_type_of_bind bind in
        type_check_expr env expr type_of_bind
      in
      let get_bind_env_additions (bind, _, _) =
        let names_types_sources = get_names_and_types bind in
        List.map (fun (name, typ, _) -> (name, typ)) names_types_sources
      in
      let bindings_errs = get_binding_errors first in
      let env' = get_bind_env_additions first @ env in
      bindings_errs @ type_check_expr env' (ELet (rest, body, source)) typ
  | _, _ ->
      (* if none of the rules above worked, then we don't typecheck *)
      failwith "Type error occurred"
;;

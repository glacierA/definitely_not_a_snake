open Exprs
open Phases

type 'a typ =
  | TyVar of string * 'a (* type variables like tau_1 *)
  | TyCon of string * 'a (* type constants like Int or Bool *)
  | TyArr of 'a typ list * 'a typ (* Arrow types, containing argument types and return type *)
  | TyBlank of 'a (* the programmer didn't write down a type at all *)
  (* for later use *)
  | TyApp of 'a typ * 'a typ list
(* Type applications, like `int list`, if we add them *)
(* TODO: REMOVE THIS BRANCH BC NO POLYMORPHIC TYPES*)

let rec type_check (prog : sourcespan program) : sourcespan program fallible =
  match prog with
  | Program (defns, body, _) -> (
      let type_check_result = type_check_expr [] body (TyBlank ()) in
      match type_check_result with
      | Ok _ -> Ok prog
      | Error errs -> Error errs )

and type_check_expr (env : (string * unit typ) list) (e : sourcespan expr) (typ : unit typ) :
    sourcespan expr fallible =
  let result =
    match e, typ with
    | _, TyBlank _ -> failwith "Program is not fully annotated, and cannot be typechecked"
    | ENum _, TyCon("Int", _) -> exp (* by T-Int *)
    | EBool _, TyCon("Bool", _) -> exp (* by T-Bool *)
    | EPrim2(Less, e1, e2, loc), TyCon("Bool", _) ->
      type_check_exp env e1 (TyCon("Int", ()));
      type_check_exp env e2 (TyCon("Int", ()));
      exp (* by T-LessThan *)
    | ...
    | _, _ ->
      (* if none of the rules above worked, then we don't typecheck *)
      failwith "Type error occurred"
  in
  Ok e
;;

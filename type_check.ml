open Constants
open Errors
open Exprs
open Phases
open Pretty
open Types
open Utils

let rec get_names_and_types bind =
  match bind with
  | BBlank _ -> []
  | BName (name, typ, source) -> [(name, typ, source)]
  | BTuple (binds, _) -> List.concat (List.map get_names_and_types binds)
;;

let get_bind_env_additions bind =
  let names_types_sources = get_names_and_types bind in
  List.map (fun (name, typ, _) -> (name, typ)) names_types_sources
;;

let get_binding_env_additions (bind, _, _) =
  let names_types_sources = get_names_and_types bind in
  List.map (fun (name, typ, _) -> (name, typ)) names_types_sources
;;

let check_bounds expr size idx =
  if Int64.compare idx Int64.zero < 0 then
    [GetTooLow (expr, size, Int64.to_int idx)]
  else if Int64.compare idx (Int64.of_int size) >= 0 then
    [GetTooHigh (expr, size, Int64.to_int idx)]
  else
    []
;;

let rec replace_with (env : (string * typ) list) (typ : typ) : typ =
  match typ with
  | TyBlank | TyNil | TyInt | TyBool | TyAny | TyName _ -> typ
  | TyVar name ->
      if List.mem_assoc name env then
        let res = List.assoc name env in
        res
      else
        typ
  | TyTup types ->
      TyTup (List.map (replace_with env) types) (* All the types of elements in a tuple *)
  | TyArr (args, out) ->
      TyArr (List.map (replace_with env) args, replace_with env out)
      (* Arrow types, containing argument types and return type *)
  | TyApp (base, apps) -> TyApp (replace_with env base, List.map (replace_with env) apps)
  | TyUnion (name, variants) ->
      let names, typs = List.split variants in
      let typs' = List.map (replace_with env) typs in
      TyUnion (name, List.combine names typs')
;;

(* This function requires that the expression is type sound *)
let rec type_of
    (type_env : (string * typ) list)
    (var_env : (string * typ) list)
    (expr : sourcespan expr) : typ =
  let find_parent_of_variant name env =
    let _, types = List.split env in
    let correct_type typ =
      match typ with
      | TyUnion (_, variants) -> List.mem_assoc name variants
      | _ -> false
    in
    try List.find correct_type types with _ -> failwith "CHECKING"
  in
  match expr with
  | ENumber _ -> TyInt (* by T-Int *)
  | EBool _ -> TyBool (* by T-Bool *)
  | ENil _ -> TyNil
  | EId (id, source) ->
      let typ =
        try List.assoc id var_env
        with _ ->
          print_endline "ERROR:";
          List.iter print_endline (List.map fst var_env);
          raise
            (InternalCompilerError
               (Printf.sprintf "TEMP ERROR: %s at %s" id (string_of_sourcespan source)) )
      in
      typ
  | EIf (_, thn, _, _) -> type_of type_env var_env thn
  | EPrim1 (Not, _, _) -> TyBool
  | EPrim1 (PrintStack, e, _) -> type_of type_env var_env e
  | EPrim1 ((Add1 | Sub1), _, _) -> TyInt
  | EPrim1 ((IsBool | IsNum | IsTuple), _, _) -> TyBool
  | EPrim2 (Eq, _, _, _) -> TyBool
  | EPrim2 ((And | Or), _, _, _) -> TyBool
  | EPrim2 ((Plus | Minus | Times), _, _, _) -> TyInt
  | EPrim2 ((Less | LessEq | GreaterEq | Greater), _, _, _) -> TyBool
  | ESeq (_, snd, _) -> type_of type_env var_env snd
  | ELet ([], body, _) -> type_of type_env var_env body
  | ELet (first :: rest, body, source) ->
      let env' = get_binding_env_additions first @ var_env in
      type_of type_env env' (ELet (rest, body, source))
  | ETuple (exprs, _) -> TyTup (List.map (type_of type_env var_env) exprs)
  | EGetItem (tup_expr, ENumber (n, _), _) -> (
      let tup_expr_type = type_of type_env var_env tup_expr in
      match tup_expr_type with
      | TyTup types -> List.nth types (Int64.to_int n)
      | _ -> raise (InternalCompilerError "") )
  | ESetItem (_, _, value, _) -> type_of type_env var_env value
  | ELambda (args, _, output, _) -> TyArr (List.map get_type_of_bind args, output)
  | EApp (func, _, parametric_types, _, _) -> (
      let func_type = type_of type_env var_env func in
      match func_type with
      | TyArr (typ_args, out) ->
          let parametric_args =
            remove_dups (List.flatten (List.map get_parametric_args typ_args))
          in
          let parametric_type_env = List.combine parametric_args parametric_types in
          let out = replace_with parametric_type_env out in
          out
      | _ -> raise (InternalCompilerError "Expected a function but got") )
  | EVariant (name, _, _) -> find_parent_of_variant name type_env
  | EMatch (_, branches, _) -> (
    match branches with
    | [] -> raise (InternalCompilerError "Matches should have branches")
    | (_, binds, body) :: _ ->
        let env' = List.flatten (List.map get_bind_env_additions binds) @ var_env in
        type_of type_env env' body )
  | _ -> raise (NotYetImplemented (Printf.sprintf "bleh %s" (string_of_expr expr)))
;;

let type_check_tuple_access
    (type_env : (string * typ) list)
    (env : (string * typ) list)
    (tup_expr : sourcespan expr)
    (index : Int64.t)
    (typ : typ) =
  let tuple_typ = type_of type_env env tup_expr in
  match tuple_typ with
  | TyTup types ->
      let tuple_bounds_errs = check_bounds tup_expr (List.length types) index in
      if List.length tuple_bounds_errs = 0 then
        let nth_type = List.nth types (Int64.to_int index) in
        if same_type typ nth_type then
          []
        else
          [TypeMismatchError (typ, tup_expr, nth_type)]
      else
        tuple_bounds_errs
  | _ -> [AccessNotTuple tup_expr]
;;

let same_type (expected, actual) = same_type expected actual

let mismatch_err (expected, actual) =
  InternalCompilerError
    (Printf.sprintf "Expected %s but got %s" (string_of_type expected) (string_of_type actual))
;;

(* Type applications, like `int list`, if we add them *)

let rec type_check (prog : sourcespan program) : sourcespan program fallible =
  match prog with
  | Program (types, defns, body, _) -> (
      print_endline "AT TYPE CHECK";
      let union_types = get_union_types types in
      let variant_types = get_variant_type types in
      let all_types = union_types @ variant_types in
      let env, errs = type_check_groups all_types built_in_types defns in
      print_endline "AT TYPE CHECK 2";
      let type_check_errs = type_check_expr all_types env body TyAny in
      let all_errs = errs @ type_check_errs in
      print_endline "MADE IT THROUGH TYPE CHECK";
      match all_errs with
      | [] -> Ok prog
      | errs -> Error errs )

and type_check_decl types_env (env : (string * typ) list) (decl : sourcespan decl) : exn list =
  let (DFun (_, binds, body, typ, _)) = decl in
  let bindings = List.concat (List.map get_bind_env_additions binds) in
  let env' = bindings @ env in
  type_check_expr types_env env' body typ

and type_check_group types_env (env : (string * typ) list) (decls : sourcespan decl list) :
    (string * typ) list * exn list =
  let get_name_typ decl =
    let (DFun (name, binds, _, typ, _)) = decl in
    let arg_types = List.map get_type_of_bind binds in
    (name, TyArr (arg_types, typ))
  in
  print_endline "BEFORE DECL CHECK";
  let func_types = List.map get_name_typ decls in
  let env' = func_types @ env in
  let err_lists = List.map (type_check_decl types_env env') decls in
  print_endline "AFTER DECL CHECK";
  let errs = List.flatten err_lists in
  (func_types, errs)

and type_check_groups
    types_env
    (built_ins : (string * typ) list)
    (decls_list : sourcespan decl list list) : (string * typ) list * exn list =
  let stuff =
    List.fold_left
      (fun (env, errs) decls ->
        let env2, errs2 = type_check_group types_env env decls in
        (env2 @ env, errs2 @ errs) )
      (built_ins, []) decls_list
  in
  let types, errs = stuff in
  (built_ins @ types, errs)

and type_check_app types_env env func_expr arg_exprs parametric_types expected_type =
  (* hack to use type_of *)
  let arg_errs_list = List.map (fun expr -> type_check_expr types_env env expr TyAny) arg_exprs in
  let arg_errs = List.concat arg_errs_list in
  if List.length arg_errs > 0 then
    arg_errs
  else
    let type_of_func = type_of types_env env func_expr in
    let type_of_args = List.map (type_of types_env env) arg_exprs in
    match type_of_func with
    | TyArr (typ_args, out) ->
        let check_args typ_args out =
          let expected_arity = List.length typ_args in
          let actual_arity = List.length type_of_args in
          if actual_arity = expected_arity then
            let zipped_types = (expected_type, out) :: List.combine typ_args type_of_args in
            let mismatched_types = List.filter (Fun.negate same_type) zipped_types in
            List.map mismatch_err mismatched_types
          else
            let function_source = get_tag_E func_expr in
            [AppArityMismatchError (func_expr, expected_arity, actual_arity, function_source)]
        in
        let parametric_args = remove_dups (List.flatten (List.map get_parametric_args typ_args)) in
        if List.length parametric_args = List.length parametric_types then
          let parametric_type_env = List.combine parametric_args parametric_types in
          let typ_args = List.map (replace_with parametric_type_env) typ_args in
          let out = replace_with parametric_type_env out in
          check_args typ_args out
        else if parametric_types = [] then
          check_args typ_args out
        else
          (* let _ =
            print_endline
              (Printf.sprintf "Type Args: %s. Parametric Args: %s. Parametric Types: %s"
                 (Pretty.join_types typ_args)
                 (ExtString.String.join " " parametric_args)
                 (Pretty.join_types parametric_types) )
          in *)
          [InternalCompilerError "Incorrect Number of Parametric Function Arguments Passed in"]
    | _ -> [TypeError (TyArr (type_of_args, expected_type), func_expr)]

and type_check_expr
    (types_env : (string * typ) list)
    (env : (string * typ) list)
    (expr : sourcespan expr)
    (typ : typ) : exn list =
  let type_check_variant_to_args variant_typ content source =
    match (variant_typ, content) with
    | TyTup [], [] -> []
    | _, [item] -> type_check_expr types_env env item variant_typ
    | _, items -> type_check_expr types_env env (ETuple (items, source)) variant_typ
  in
  let type_check_variant_to_binds variant_typ content source =
    let same_type =
      match (variant_typ, content) with
      | TyTup [], [] -> true
      | _, [item] -> same_type (get_type_of_bind item, variant_typ)
      | _, items -> same_type (TyTup (List.map get_type_of_bind items), variant_typ)
    in
    if same_type then
      []
    else
      (* TODO *)
      [InternalCompilerError "Mismatched args at"]
  in
  match (expr, typ) with
  | _, TyBlank -> failwith "Program is not fully annotated, and cannot be typechecked"
  | ENumber _, (TyInt | TyAny) -> [] (* by T-Int *)
  | EBool _, (TyBool | TyAny) -> [] (* by T-Bool *)
  | ENil _, (TyNil | TyAny) -> []
  | EId (id, _), typ ->
      let type_of_id =
        try List.assoc id env
        with _ ->
          print_endline "ERROR:";
          List.iter print_endline (List.map fst env);
          raise (InternalCompilerError (Printf.sprintf "TEMP ERROR: %s" id))
      in
      if same_type (typ, type_of_id) then
        []
      else
        [TypeMismatchError (typ, expr, type_of_id)]
  | EIf (cond, thn, els, _), typ ->
      let cond_errs = type_check_expr types_env env cond TyBool in
      let thn_errs = type_check_expr types_env env thn typ in
      let els_errs = type_check_expr types_env env els typ in
      let diverge_errs =
        if
          thn_errs = []
          && els_errs = []
          && not (same_type (type_of types_env env thn, type_of types_env env els))
        then
          [ InternalCompilerError
              (Printf.sprintf "Divergent if branches %s and %s"
                 (string_of_type (type_of types_env env thn))
                 (string_of_type (type_of types_env env els)) ) ]
        else
          []
      in
      cond_errs @ thn_errs @ els_errs @ diverge_errs
  | EPrim1 (Not, e, _), (TyBool | TyAny) -> type_check_expr types_env env e TyBool
  | EPrim1 (PrintStack, e, _), TyVar "$tau1" ->
      type_check_expr types_env env e (TyVar "$tau1") (* TODO: COME BCAK TO DO THIS*)
  | EPrim1 ((Add1 | Sub1), e, _), (TyInt | TyAny) -> type_check_expr types_env env e TyInt
  | EPrim1 ((IsBool | IsNum | IsTuple), e, _), (TyBool | TyAny) ->
      type_check_expr types_env env e TyAny
  | EPrim2 (Eq, e1, e2, _), (TyBool | TyAny) ->
      let errs1 = type_check_expr types_env env e1 TyAny in
      let errs2 = type_check_expr types_env env e2 TyAny in
      if errs1 @ errs2 = [] then
        let type_1 = type_of types_env env e1 in
        let type_2 = type_of types_env env e2 in
        if type_1 = type_2 then
          []
        else
          [TypeError (type_2, e2)]
      else
        []
  | EPrim2 ((And | Or), e1, e2, _), (TyBool | TyAny) ->
      type_check_expr types_env env e1 TyBool @ type_check_expr types_env env e2 TyBool
  | EPrim2 ((Plus | Minus | Times), e1, e2, _), (TyInt | TyAny) ->
      type_check_expr types_env env e1 TyInt @ type_check_expr types_env env e2 TyInt
  | EPrim2 ((Less | LessEq | GreaterEq | Greater), e1, e2, _), (TyBool | TyAny) ->
      type_check_expr types_env env e1 TyInt @ type_check_expr types_env env e2 TyInt
  | ELet ([], body, _), typ -> type_check_expr types_env env body typ
  | ELet (first :: rest, body, source), typ ->
      let get_binding_errors (bind, expr, _) =
        let type_of_bind = get_type_of_bind bind in
        match (expr, type_of_bind) with
        | ELambda (args, _, typ, _), TyBlank ->
            let arg_types = List.map get_type_of_bind args in
            type_check_expr types_env env expr (TyArr (arg_types, typ))
        | _ -> type_check_expr types_env env expr type_of_bind
      in
      let bindings_errs = get_binding_errors first in
      let env' = get_binding_env_additions first @ env in
      bindings_errs @ type_check_expr types_env env' (ELet (rest, body, source)) typ
  | ETuple (exprs, _), TyAny ->
      let expr_errs = List.map (fun expr -> type_check_expr types_env env expr TyAny) exprs in
      List.concat expr_errs
  | ETuple (exprs, source), TyTup types ->
      let num_exprs = List.length exprs in
      let num_types = List.length types in
      let errors =
        if num_exprs = num_types then
          let expr_types = List.combine exprs types in
          let expr_type_errs =
            List.map (fun (expr, typ) -> type_check_expr types_env env expr typ) expr_types
          in
          List.concat expr_type_errs
        else
          [TupleDestructureMismatchError (expr, num_exprs, source)]
        (*TUPLE SIZE TYPE MISMATCH*)
      in
      errors
  | EGetItem (tup_expr, ENumber (n, _), _), typ ->
      let tup_err = type_check_expr types_env env tup_expr TyAny in
      if List.length tup_err = 0 then
        type_check_tuple_access types_env env tup_expr n typ
      else
        tup_err
  | ESetItem (tup_expr, ENumber (n, _), value, _), typ ->
      let tup_err = type_check_expr types_env env tup_expr TyAny in
      let val_err = type_check_expr types_env env value typ in
      let tup_and_val_err = tup_err @ val_err in
      if List.length tup_and_val_err = 0 then
        type_check_tuple_access types_env env tup_expr n typ
      else
        tup_and_val_err
  | ESeq (fst, snd, _), typ ->
      let fst_type_check = type_check_expr types_env env fst TyAny in
      let snd_type_check = type_check_expr types_env env snd typ in
      fst_type_check @ snd_type_check
  | ELambda (args, body, func_typ, _), typ ->
      let env' = List.concat (List.map get_bind_env_additions args) @ env in
      let body_errs = type_check_expr types_env env' body func_typ in
      let lambda_errs =
        match typ with
        | TyArr (typ_args, output_type) ->
            let arg_length = List.length args in
            let typ_arg_length = List.length typ_args in
            if arg_length = typ_arg_length then
              let lambda_arg_types = List.map get_type_of_bind args in
              let zipped_types =
                (output_type, func_typ) :: List.combine typ_args lambda_arg_types
              in
              let mismatched_types = List.filter (Fun.negate same_type) zipped_types in
              List.map mismatch_err mismatched_types
            else
              [InternalCompilerError "EXPECTED # ARGS BUT GOT #"]
        | TyAny -> []
        | _ -> [TypeError (typ, expr)]
      in
      lambda_errs @ body_errs
  | EApp (func_expr, arg_exprs, typs, Native, _), typ ->
      type_check_app types_env env func_expr arg_exprs typs typ
  | EApp (func_expr, arg_exprs, typs, (Unknown | Snake), _), typ ->
      let func_err = type_check_expr types_env env func_expr TyAny in
      if List.length func_err = 0 then
        type_check_app types_env env func_expr arg_exprs typs typ
      else
        func_err
  | ELetRec (bindings, body, _), typ ->
      let get_name_typ (bind, _, _) =
        match bind with
        | BName (name, typ, _) -> (name, typ)
        | _ -> raise (InternalCompilerError "LetRec should only have names")
      in
      let type_check_binding env (bind, body, _) =
        match bind with
        | BName (_, typ, _) -> type_check_expr types_env env body typ
        | _ -> raise (InternalCompilerError "LetRec should only have names")
      in
      let env' = List.map get_name_typ bindings @ env in
      let err_lists = List.map (type_check_binding env') bindings in
      let errs = List.flatten err_lists in
      let body_errs = type_check_expr types_env env' body typ in
      errs @ body_errs
  | EVariant (name, content, source), typ -> (
    match typ with
    | TyName union_name -> (
        let union = try List.assoc union_name types_env with _ -> failwith "DOG" in
        match union with
        | TyUnion (_, variants) ->
            let variant_typ = try List.assoc name variants with _ -> failwith "DOG2" in
            type_check_variant_to_args variant_typ content source
        | _ -> [TypeError (typ, expr)] )
    | TyAny ->
        let type_of_name = try List.assoc name types_env with _ -> failwith "DOG3" in
        type_check_variant_to_args type_of_name content source
    | _ -> [TypeError (typ, expr)] )
  | EMatch (expr, branches, source), typ ->
      let expr_errs = type_check_expr types_env env expr TyAny in
      print_endline "AFTER EXPR CHECK";
      let type_of_branch (_, args, body) =
        let env' = List.flatten (List.map get_bind_env_additions args) @ env in
        type_of types_env env' body
      in
      let type_check_branch branches (name, variant_typ) =
        let correct_branch (branch_name, _, _) = branch_name = name in
        let branches = List.find_all correct_branch branches in
        match branches with
        | [] -> [InternalCompilerError "Missing a branch for type %s"]
        | [(_, args, body)] ->
            let correct_args_errs = type_check_variant_to_binds variant_typ args source in
            let env' = List.flatten (List.map get_bind_env_additions args) @ env in
            let body_errs = type_check_expr types_env env' body typ in
            correct_args_errs @ body_errs
        | _ :: _ :: _ -> [InternalCompilerError "Duplicate branches for type %s"]
      in
      let rec all_same_typ types =
        match types with
        | [] -> raise (InternalCompilerError "Matches should never be empty")
        | [_] -> true
        | first :: second :: rest -> same_type (first, second) && all_same_typ (second :: rest)
      in
      if expr_errs = [] then
        let type_of_expr = type_of types_env env expr in
        match type_of_expr with
        | TyName name -> (
          match try List.assoc name types_env with _ -> failwith "DOG4" with
          | TyUnion (_, variants) ->
              let num_variants = List.length variants in
              let num_branches = List.length branches in
              if num_variants = num_branches then
                let _ = print_endline "BEFORE BRANCH CHECK" in
                let branch_errs = List.flatten (List.map (type_check_branch branches) variants) in
                if branch_errs = [] then
                  let _ = print_endline "BEFORE TYPE BRANCH CHECK" in
                  let branch_types = List.map type_of_branch branches in
                  let _ = print_endline "AFTER TYPE BRANCH CHECK" in
                  if not (all_same_typ branch_types) then
                    [InternalCompilerError "Diverging branches in a match"]
                  else
                    []
                else
                  []
              else
                [InternalCompilerError "Same number of variants and matches"]
          | _ -> [InternalCompilerError "Wrong type"] )
        | _ -> [InternalCompilerError "Wrong type of argument"]
      else
        expr_errs
      (* match typ with 
    | TyName union_name *)
  | _, _ ->
      (* if none of the rules above worked, then we don't typecheck *)
      [TypeError (typ, expr)]
;;

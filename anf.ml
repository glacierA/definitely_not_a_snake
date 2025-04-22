open Exprs
open Errors
open Printf
open Pretty

let gen_name expr =
  match expr with
  | EPrim1 (_, _, tag) -> sprintf "unary_%d" tag
  | EPrim2 (_, _, _, tag) -> sprintf "binop_%d" tag
  | EIf (_, _, _, tag) -> sprintf "if_%d" tag
  | EApp (_, _, _, _, tag) -> sprintf "app_%d" tag
  | ETuple (_, tag) -> sprintf "tuple_%d" tag
  | EGetItem (_, _, tag) -> sprintf "getitem_%d" tag
  | ESetItem (_, _, _, tag) -> sprintf "setitem_%d" tag
  | ELambda (_, _, _, tag) -> sprintf "lambda_%d" tag
  | EVariant (_, _, tag) -> sprintf "variant_%d" tag
  | EMatch (_, _, tag) -> sprintf "match_%d" tag
  | _ -> raise (InternalCompilerError "Only need to generate names for exprs that become cexprs")
;;

(* This data type lets us keep track of how a binding was introduced.
   We'll use it to discard unnecessary Seq bindings, and to distinguish
   letrec from let. Essentially, it accumulates just enough information
   in our binding list to tell us how to reconstruct an appropriate aexpr. *)
type 'a anf_bind =
  | BSeq of 'a cexpr
  | BLet of string * 'a cexpr
  | BLetRec of (string * 'a cexpr) list

let bind_to_name bind =
  match bind with
  | BName (name, _, _) -> name
  | _ -> raise (InternalCompilerError "Bindings should be desugared into names")
;;

let rec helpC (e : tag expr) : unit cexpr * unit anf_bind list =
  match e with
  | EPrim1 (op, arg, _) ->
      let arg_imm, arg_setup = helpI arg in
      (CPrim1 (op, arg_imm, ()), arg_setup)
  | EPrim2 (op, left, right, _) -> (
      let left_imm, left_setup = helpI left in
      let right_imm, right_setup = helpI right in
      match op with
      | And -> (CShortCircuit (CAnd, left_imm, helpA right, ()), left_setup)
      | Or -> (CShortCircuit (COr, left_imm, helpA right, ()), left_setup)
      | _ -> (CPrim2 (prim2_to_cprim2 op, left_imm, right_imm, ()), left_setup @ right_setup) )
  | EIf (cond, _then, _else, _) ->
      let cond_imm, cond_setup = helpI cond in
      (CIf (cond_imm, helpA _then, helpA _else, ()), cond_setup)
  | ELet ([], body, _) -> helpC body
  | ELet ((BBlank _, exp, _) :: rest, body, pos) ->
      let exp_ans, exp_setup = helpC exp in
      let body_ans, body_setup = helpC (ELet (rest, body, pos)) in
      (body_ans, exp_setup @ [BSeq exp_ans] @ body_setup)
  | ELet ((BName (bind, _, _), exp, _) :: rest, body, pos) ->
      let exp_ans, exp_setup = helpC exp in
      let body_ans, body_setup = helpC (ELet (rest, body, pos)) in
      (body_ans, exp_setup @ [BLet (bind, exp_ans)] @ body_setup)
  | ELet ((BTuple (_, _), _, _) :: _, _, _) ->
      raise (InternalCompilerError "Tuple bindings should have been desugared away")
  | ESeq (e1, e2, _) ->
      let e1_ans, e1_setup = helpC e1 in
      let e2_ans, e2_setup = helpC e2 in
      (e2_ans, e1_setup @ [BSeq e1_ans] @ e2_setup)
  | EApp (func, args, typs, call_type, _) ->
      (* TODO: ADD TYPES TO CAPP FOR UNION *)
      let func_ans, func_setup = helpI func in
      let ans_pairs = List.map helpI args in
      let args, context_lists = List.split ans_pairs in
      let contexts = List.concat context_lists in
      (CApp (func_ans, args, call_type, ()), func_setup @ contexts)
  | ETuple (args, _) ->
      let ans_pairs = List.map helpI args in
      let args, context_lists = List.split ans_pairs in
      let contexts = List.concat context_lists in
      (CTuple (args, ()), contexts)
  | EGetItem (tup, idx, _) ->
      let tup_imm, tup_context = helpI tup in
      let idx_imm, idx_context = helpI idx in
      (CGetItem (tup_imm, idx_imm, ()), tup_context @ idx_context)
  | ESetItem (tup, idx, newval, _) ->
      let tup_imm, tup_context = helpI tup in
      let idx_imm, idx_context = helpI idx in
      let newval_imm, newval_context = helpI newval in
      (CSetItem (tup_imm, idx_imm, newval_imm, ()), tup_context @ idx_context @ newval_context)
  | ELambda (binds, body, _, _) ->
      let names = List.map bind_to_name binds in
      let body_ans = helpA body in
      (CLambda (names, body_ans, ()), [])
  | ELetRec (bindings, body, _) ->
      let anf_binding (bind, expr, _) =
        let expr_ans, expr_context = helpC expr in
        ((bind_to_name bind, expr_ans), expr_context)
      in
      let binding_ans = List.map anf_binding bindings in
      let new_bindings, context_lists = List.split binding_ans in
      let contexts = List.concat context_lists in
      let body_ans, body_context = helpC body in
      (body_ans, contexts @ [BLetRec new_bindings] @ body_context)
  | EVariant (type_name, contents, _) ->
      let contents_immediates = List.map helpI contents in
      let imms, contexts = List.split contents_immediates in
      (CVariant (type_name, imms, ()), List.concat contexts)
  | EMatch (matched_expr, branches, _) ->
      let matched_i, matched_context = helpI matched_expr in
      let help_branch (branch_type, binds, branch_body) =
        (branch_type, List.map bind_to_name binds, helpA branch_body)
      in
      (CMatch (matched_i, List.map help_branch branches, ()), matched_context)
  | _ ->
      let imm, setup = helpI e in
      (CImmExpr imm, setup)

and helpI (e : tag expr) : unit immexpr * unit anf_bind list =
  match e with
  | ENumber (n, _) -> (ImmNum (n, ()), [])
  | EBool (b, _) -> (ImmBool (b, ()), [])
  | EId (name, _) -> (ImmId (name, ()), [])
  | ENil _ -> (ImmNil (), [])
  | ESeq (e1, e2, _) ->
      let _, e1_setup = helpI e1 in
      let e2_imm, e2_setup = helpI e2 in
      (e2_imm, e1_setup @ e2_setup)
  | ELet ([], body, _) -> helpI body
  | ELet ((BBlank _, exp, _) :: rest, body, pos) ->
      let _, exp_setup = helpI exp in
      let body_ans, body_setup = helpI (ELet (rest, body, pos)) in
      (body_ans, exp_setup @ body_setup)
  | ELet ((BName (bind, _, _), exp, _) :: rest, body, pos) ->
      let exp_ans, exp_setup = helpC exp in
      let body_ans, body_setup = helpI (ELet (rest, body, pos)) in
      (body_ans, exp_setup @ [BLet (bind, exp_ans)] @ body_setup)
  | ELet ((BTuple _, _, _) :: _, _, _) ->
      raise (InternalCompilerError "Tuple bindings should have been desugared away")
  | ELetRec (bindings, body, _) ->
      let anf_binding (bind, expr, _) =
        let expr_ans, expr_context = helpC expr in
        ((bind_to_name bind, expr_ans), expr_context)
      in
      let binding_ans = List.map anf_binding bindings in
      let new_bindings, context_lists = List.split binding_ans in
      let contexts = List.concat context_lists in
      let body_ans, body_context = helpI body in
      (body_ans, contexts @ [BLetRec new_bindings] @ body_context)
  | ETuple _
   |EGetItem _
   |ESetItem _
   |EPrim1 _
   |EPrim2 _
   |EIf _
   |ELambda _
   |EApp _
   |EMatch _
   |EVariant _ ->
      let cexpr, context = helpC e in
      let name = gen_name e in
      (ImmId (name, ()), context @ [BLet (name, cexpr)])

(* Hint: use BLet to bind the result *)
(* Hint: use BLetRec for each of the binds, and BLet for the final answer *)
and helpA e : unit aexpr =
  let ans, ans_setup = helpC e in
  List.fold_right
    (fun bind body ->
      (* Here's where the anf_bind datatype becomes most useful:
              BSeq binds get dropped, and turned into ASeq aexprs.
              BLet binds get wrapped back into ALet aexprs.
              BLetRec binds get wrapped back into ALetRec aexprs.
            Syntactically it looks like we're just replacing Bwhatever with Awhatever,
            but that's exactly the information needed to know which aexpr to build. *)
      match bind with
      | BSeq exp -> ASeq (exp, body, ())
      | BLet (name, exp) -> ALet (name, exp, body, ())
      | BLetRec names -> ALetRec (names, body, ()) )
    ans_setup (ACExpr ans)
;;

let anf (p : tag program) : unit aprogram =
  let helpP (p : tag program) : unit aprogram =
    match p with
    | Program (types, [], body, _) -> AProgram (List.map untagT types, helpA body, ())
    | _ -> raise (InternalCompilerError "Top-level declarations should have been desugared away")
  in
  helpP p
;;

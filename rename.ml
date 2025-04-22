open Errors
open Exprs
open Printf
open Utils

(* ASSUMES desugaring is complete *)
let rename (p : tag program) : tag program =
  let rec rename env p =
    match p with
    | Program (typedefs, decls, body, tag) ->
        Program
          (typedefs, List.map (fun group -> List.map (helpD env) group) decls, helpE env body, tag)
  (* RENAME TYPEDEFS SOON *)
  and helpD env decl =
    match decl with
    | DFun (name, args, body, typ, tag) ->
        let newArgs, env' = helpBS env args in
        DFun (name, newArgs, helpE env' body, typ, tag)
  and helpB env b =
    match b with
    | BBlank _ -> (b, env)
    | BName (name, typ, tag) ->
        let name' = sprintf "%s_%d" name tag in
        (BName (name', typ, tag), (name, name') :: env)
    | BTuple (binds, tag) ->
        let binds', env' = helpBS env binds in
        (BTuple (binds', tag), env')
  and helpBS env (bs : tag bind list) =
    match bs with
    | [] -> ([], env)
    | b :: bs ->
        let b', env' = helpB env b in
        let bs', env'' = helpBS env' bs in
        (b' :: bs', env'')
  and helpBG env (bindings : tag binding list) =
    match bindings with
    | [] -> ([], env)
    | (b, e, a) :: bindings ->
        let b', env' = helpB env b in
        let e' = helpE env e in
        let bindings', env'' = helpBG env' bindings in
        ((b', e', a) :: bindings', env'')
  and helpE env e =
    match e with
    | ESeq (e1, e2, tag) -> ESeq (helpE env e1, helpE env e2, tag)
    | ETuple (es, tag) -> ETuple (List.map (helpE env) es, tag)
    | EGetItem (e, idx, tag) -> EGetItem (helpE env e, helpE env idx, tag)
    | ESetItem (e, idx, newval, tag) -> ESetItem (helpE env e, helpE env idx, helpE env newval, tag)
    | EPrim1 (op, arg, tag) -> EPrim1 (op, helpE env arg, tag)
    | EPrim2 (op, left, right, tag) -> EPrim2 (op, helpE env left, helpE env right, tag)
    | EIf (c, t, f, tag) -> EIf (helpE env c, helpE env t, helpE env f, tag)
    | ENumber _ -> e
    | EBool _ -> e
    | ENil _ -> e
    | EId (name, tag) ->
        EId ((try find env name with _ -> failwith (sprintf "RENAME: %s" name)), tag)
    | EApp (func, args, typs, call_type, tag) -> (
      match (func, call_type) with
      | EId _, Native -> EApp (func, List.map (helpE env) args, typs, call_type, tag)
      | _ -> EApp (helpE env func, List.map (helpE env) args, typs, call_type, tag) )
    | ELet (binds, body, tag) ->
        let binds', env' = helpBG env binds in
        let body' = helpE env' body in
        ELet (binds', body', tag)
    | ELetRec (bindings, body, tag) ->
        let revbinds, env =
          List.fold_left
            (fun (revbinds, env) (b, e, t) ->
              let b, env = helpB env b in
              ((b, e, t) :: revbinds, env) )
            ([], env) bindings
        in
        let bindings' =
          List.fold_left (fun bindings (b, e, tag) -> (b, helpE env e, tag) :: bindings) [] revbinds
        in
        let body' = helpE env body in
        ELetRec (bindings', body', tag)
    | ELambda (binds, body, typ, tag) ->
        let binds', env' = helpBS env binds in
        let body' = helpE env' body in
        ELambda (binds', body', typ, tag)
    | EVariant (name, args, tag) ->
        (* TODO: Rename variants MAYBE *)
        let args = List.map (helpE env) args in
        EVariant (name, args, tag)
    | EMatch (expr, clauses, tag) ->
        (* TODO: Rename variants MAYBE *)
        let rename_clause (name, binds, expr) =
          let binds, env' = helpBS env binds in
          (name, binds, helpE env' expr)
        in
        EMatch (helpE env expr, List.map rename_clause clauses, tag)
  in
  rename [] p
;;

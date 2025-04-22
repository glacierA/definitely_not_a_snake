open Errors
open Exprs
open Printf

(* I really hope this function stays unique across all of the calls after i moved it to the top level *)
let gensym =
  let next = ref 0 in
  fun name ->
    next := !next + 1;
    sprintf "%s_%d" name !next
;;

(* write a description for this fn *)
let combine_binding (inner_expr : unit expr) (binding : unit binding) =
  match binding with
  | BBlank _, expr, () -> ESeq (expr, inner_expr, ())
  | BName (name, typ, ()), expr, _ -> ELet ([(BName (name, typ, ()), expr, ())], inner_expr, ())
  | BTuple _, _, () ->
      raise (InternalCompilerError "BTuples Should be desugared by this point in time")
;;

let rec bind_to_binding (bind : unit bind) (expr : unit expr) : unit binding list =
  match bind with
  | BBlank _ -> [(BBlank (), expr, ())]
  | BName (id, typ, _) -> [(BName (id, typ, ()), expr, ())]
  | BTuple (binds, _) ->
      let tuple_name = gensym "tuple" in
      let tuple_id = EId (tuple_name, ()) in
      let types = List.map get_type_of_bind binds in
      let tuple_binding = (BName (tuple_name, TyTup types, ()), expr, ()) in
      let get_expr idx = EGetItem (tuple_id, ENumber (Int64.of_int idx, ()), ()) in
      let bindings =
        List.mapi (fun idx inner_bind -> bind_to_binding inner_bind (get_expr idx)) binds
      in
      List.concat bindings
      @ [ ( BBlank (),
            EPrim2 (CheckSize, expr, ENumber (Int64.of_int (List.length binds), ()), ()),
            () );
          tuple_binding ]
;;

let destructure_bind (old_binds, old_body) bind =
  let bind_type = get_type_of_bind bind in
  match bind with
  | BBlank _ -> (old_binds @ [BName (gensym "arg_", bind_type, ())], old_body)
  | BName _ -> (old_binds @ [bind], old_body)
  | BTuple (_, _) ->
      let arg_name = gensym "arg_" in
      let new_bind = BName (arg_name, bind_type, ()) in
      let arg_id = EId (arg_name, ()) in
      let bindings = bind_to_binding bind arg_id in
      (new_bind :: old_binds, List.fold_left combine_binding old_body bindings)
;;

let desugar (p : sourcespan program) : unit program =
  let rec helpP (p : sourcespan program) =
    match p with
    | Program (typedefs, decls, body, _) ->
        (* This particular desugaring will convert declgroups into ELetRecs *)
        let wrap_G g body =
          match g with
          | [] -> body
          | _ :: _ -> ELetRec (helpG g, body, ())
        in
        Program (List.map untagT typedefs, [], List.fold_right wrap_G decls (helpE body), ())
  and helpG g = List.map helpD g
  and helpD d =
    match d with
    | DFun (name, args, body, typ, _) ->
        let untagged_binds = List.map untagB args in
        let desugared_body = helpE body in
        let new_args, body_with_tuple_binds =
          List.fold_left destructure_bind ([], desugared_body) untagged_binds
        in
        ( BName (name, TyArr (List.map get_type_of_bind args, typ), ()),
          ELambda (new_args, body_with_tuple_binds, typ, ()),
          () )
  and helpE e =
    match e with
    | ESeq (e1, e2, _) -> ELet ([(BBlank (), helpE e1, ())], helpE e2, ())
    | ETuple (exprs, _) -> ETuple (List.map helpE exprs, ())
    | EGetItem (e, idx, _) -> EGetItem (helpE e, helpE idx, ())
    | ESetItem (e, idx, newval, _) -> ESetItem (helpE e, helpE idx, helpE newval, ())
    | EId (x, _) -> EId (x, ())
    | ENumber (n, _) -> ENumber (n, ())
    | EBool (b, _) -> EBool (b, ())
    | ENil _ -> ENil ()
    | EPrim1 (op, e, _) -> EPrim1 (op, helpE e, ())
    | EPrim2 (op, e1, e2, _) -> EPrim2 (op, helpE e1, helpE e2, ())
    | EIf (cond, thn, els, _) -> EIf (helpE cond, helpE thn, helpE els, ())
    | EApp (name, args, typs, call_type, _) ->
        let call_type =
          if call_type = Unknown then
            Snake
          else
            call_type
        in
        EApp (helpE name, List.map helpE args, typs, call_type, ())
    | ELet ([], body, _) -> helpE body
    | ELambda (binds, body, typ, _) ->
        let untagged_binds = List.map untagB binds in
        let desugared_body = helpE body in
        let destructured_binds, body_with_destructured_tuples =
          List.fold_left destructure_bind ([], desugared_body) untagged_binds
        in
        ELambda (destructured_binds, body_with_destructured_tuples, typ, ())
    | ELet ((bind, expr, _) :: rest, body, source) ->
        let untagged_bind = untagB bind in
        let untagged_expr = helpE expr in
        let bindings = bind_to_binding untagged_bind untagged_expr in
        List.fold_left combine_binding (helpE (ELet (rest, body, source))) bindings
    | ELetRec (bindings, body, _) ->
        let names, lambdas = List.split (List.map (fun (bind, expr, _) -> (bind, expr)) bindings) in
        let untagged_names = List.map untagB names in
        let desugared_lambdas = List.map helpE lambdas in
        let zipped_bindings = List.combine untagged_names desugared_lambdas in
        let bindings : unit binding list =
          List.map (fun (name, bound) -> (name, bound, ())) zipped_bindings
        in
        ELetRec (bindings, helpE body, ())
    | EVariant (name, args, _) -> EVariant (name, List.map helpE args, ())
    | EMatch (matched_expr, cases, _) ->
        let desugared_expr = helpE matched_expr in
        let desugar_case (name, binds, body) =
          let untagged_binds = List.map untagB binds in
          let desugared_body = helpE body in
          let destructured_binds, body_with_destructured_tuples =
            List.fold_left destructure_bind ([], desugared_body) untagged_binds
          in
          (name, destructured_binds, body_with_destructured_tuples)
        in
        EMatch (desugared_expr, List.map desugar_case cases, ())
  in
  helpP p
;;

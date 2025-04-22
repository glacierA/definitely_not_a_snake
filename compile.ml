open Printf
open Phases
open Exprs
open Assembly
open Errors
open Utils
open Constants
open Graph
open Types
module StringSet = Set.Make (String)
module IntSet = Set.Make (Int)

type 'a name_envt = (string * 'a) list

let print_env_names env = List.iter print_endline (List.map fst env)

let get_env_names env = List.fold_left ( ^ ) "" (List.map string_of_int (List.map fst env))

(* You might also find
     type 'a name_envt = 'a StringMap.t
   to be useful instead of a simple list of pairs. *)

(** Returns the stack-index (in words) of the deepest stack index used for any
   of the variables in this expression *)
let rec deepest_stack e (env : arg name_envt tag_envt) (current_env : tag) =
  let rec helpA e =
    match e with
    | ALet (name, bind, body, _) ->
        List.fold_left max 0 [name_to_offset name; helpC bind; helpA body]
    | ALetRec (binds, body, _) ->
        List.fold_left max (helpA body) (List.map (fun (name, _) -> name_to_offset name) binds)
    | ASeq (first, rest, _) -> max (helpC first) (helpA rest)
    | ACExpr e -> helpC e
  and helpC e =
    match e with
    | CIf (c, t, f, _) -> List.fold_left max 0 [helpI c; helpA t; helpA f]
    | CPrim1 (_, i, _) -> helpI i
    | CPrim2 (_, i1, i2, _) -> max (helpI i1) (helpI i2)
    | CShortCircuit (_, left, right, _) -> max (helpI left) (helpA right)
    | CApp (func, args, _, _) -> max (helpI func) (List.fold_left max 0 (List.map helpI args))
    | CTuple (vals, _) -> List.fold_left max 0 (List.map helpI vals)
    | CGetItem (t, _, _) -> helpI t
    | CSetItem (t, _, v, _) -> max (helpI t) (helpI v)
    | CLambda (_, body, tag) ->
        deepest_stack body env tag
        (* let new_env = List.mapi (fun i a -> (a, RegOffset (i + 3, RBP))) args @ env in *)
        (* deepest_stack body new_env tag *)
    | CImmExpr i -> helpI i
    | CVariant (_, contents, _) -> List.fold_left max 0 (List.map helpI contents)
    | CMatch (e, branches, _) ->
        List.fold_left max 0
          ( helpI e
          :: List.map
               (fun (_, binds, branch_body) ->
                 List.fold_left max 0 (helpA branch_body :: List.map name_to_offset binds) )
               branches )
  and helpI i =
    match i with
    | ImmNil _ -> 0
    | ImmNum _ -> 0
    | ImmBool _ -> 0
    | ImmId (name, _) -> name_to_offset name
  and name_to_offset name =
    if List.mem name built_in_helpers then
      0
    else
      let env = try List.assoc current_env env with _ -> failwith "NEWERR" in
      match
        try find env name
        with _ ->
          failwith
            ( print_env_names env;
              sprintf "ERR DEEPEST STACK: %s" name )
      with
      | RegOffset (words, RBP) -> words * -1 (* negative because stack direction *)
      | _ -> 0
  in
  max (helpA e) 0 (* if only parameters are used, helpA might return a negative value *)
;;

let rec free_varsA (name_env : unit name_envt) e : string list =
  let unsorted_vars =
    match e with
    | ASeq (cexpr, aexpr, _) -> free_varsC name_env cexpr @ free_varsA name_env aexpr
    | ALet (name, value, body, _) ->
        free_varsC name_env value @ free_varsA ((name, ()) :: name_env) body
    | ALetRec (bindings, body, _) ->
        let fun_names, exprs = List.split bindings in
        let env_mappings = List.map (fun name -> (name, ())) fun_names in
        let binding_free_vars = List.map (free_varsC (env_mappings @ name_env)) exprs in
        List.concat binding_free_vars @ free_varsA (env_mappings @ name_env) body
    | ACExpr cexpr -> free_varsC name_env cexpr
  in
  List.sort_uniq compare unsorted_vars

and free_varsC name_env e : string list =
  let helpI = free_varsI name_env in
  let unsorted_vars =
    match e with
    | CIf (c, t, f, _) -> helpI c @ free_varsA name_env t @ free_varsA name_env f
    | CPrim1 (_, i, _) -> helpI i
    | CPrim2 (_, i1, i2, _) -> helpI i1 @ helpI i2
    | CShortCircuit (_, left, right, _) -> helpI left @ free_varsA name_env right
    | CApp (func, args, _, _) -> helpI func @ List.concat (List.map helpI args)
    | CTuple (vals, _) -> List.concat (List.map helpI vals)
    | CGetItem (t, idx, _) -> helpI t @ helpI idx
    | CSetItem (t, idx, v, _) -> helpI t @ helpI idx @ helpI v
    | CLambda (args, body, _) ->
        let env_mappings = List.map (fun name -> (name, ())) args in
        let new_env = env_mappings @ name_env in
        free_varsA new_env body
    | CImmExpr i -> helpI i
    | CVariant (_, contents, _) -> List.concat (List.map helpI contents)
    | CMatch (e, contents, _) ->
        helpI e
        @ List.concat
            (List.map
               (fun (_, args, a) ->
                 let args_env = List.map (fun a -> (a, ())) args in
                 free_varsA (args_env @ name_env) a )
               contents )
  in
  List.sort_uniq compare unsorted_vars

and free_varsI name_env i : string list =
  match i with
  | ImmId (id, _) ->
      if List.mem_assoc id name_env || List.mem id built_in_helpers then
        []
      else
        [id]
  | _ -> []
;;

(* IMPLEMENT EVERYTHING BELOW *)
(* returns unbound variable names in alphabet-sorted order *)
let free_vars (e : 'a aexpr) : string list = List.sort_uniq compare (free_varsA [] e)

let free_vars_cache (prog : tag aprogram) : (tag * StringSet.t) aprogram =
  let free_varsA e = StringSet.of_list (free_varsA [] e) in
  let free_varsC e = StringSet.of_list (free_varsC [] e) in
  let free_varsI e = StringSet.of_list (free_varsI [] e) in
  let rec cacheA (e : tag aexpr) : (tag * StringSet.t) aexpr =
    let free_vars = free_varsA e in
    match e with
    | ALet (name, value, body, tag) -> ALet (name, cacheC value, cacheA body, (tag, free_vars))
    | ACExpr cexpr -> ACExpr (cacheC cexpr)
    | ASeq (fst, snd, tag) -> ASeq (cacheC fst, cacheA snd, (tag, free_vars))
    | ALetRec (bindings, body, tag) ->
        let new_binds = List.map (fun (name, bind) -> (name, cacheC bind)) bindings in
        ALetRec (new_binds, cacheA body, (tag, free_vars))
  and cacheC e : (tag * StringSet.t) cexpr =
    let free_vars = free_varsC e in
    match e with
    | CIf (c, t, f, tag) -> CIf (cacheI c, cacheA t, cacheA f, (tag, free_vars))
    | CPrim1 (op, i, tag) -> CPrim1 (op, cacheI i, (tag, free_vars))
    | CPrim2 (op, i1, i2, tag) -> CPrim2 (op, cacheI i1, cacheI i2, (tag, free_vars))
    | CShortCircuit (op, left, right, tag) ->
        CShortCircuit (op, cacheI left, cacheA right, (tag, free_vars))
    | CApp (func, args, call_type, tag) ->
        CApp (cacheI func, List.map cacheI args, call_type, (tag, free_vars))
    | CTuple (vals, tag) -> CTuple (List.map cacheI vals, (tag, free_vars))
    | CGetItem (t, idx, tag) -> CGetItem (cacheI t, cacheI idx, (tag, free_vars))
    | CSetItem (t, idx, v, tag) -> CSetItem (cacheI t, cacheI idx, cacheI v, (tag, free_vars))
    | CLambda (args, body, tag) -> CLambda (args, cacheA body, (tag, free_vars))
    | CImmExpr i -> CImmExpr (cacheI i)
    | CVariant (name, contents, tag) -> CVariant (name, List.map cacheI contents, (tag, free_vars))
    | CMatch (e, branches, tag) ->
        CMatch
          ( cacheI e,
            List.map (fun (name, binds, body) -> (name, binds, cacheA body)) branches,
            (tag, free_vars) )
  and cacheI i : (tag * StringSet.t) immexpr =
    let free_vars = free_varsI i in
    match i with
    | ImmId (id, tag) -> ImmId (id, (tag, free_vars))
    | ImmBool (b, tag) -> ImmBool (b, (tag, free_vars))
    | ImmNum (n, tag) -> ImmNum (n, (tag, free_vars))
    | ImmNil tag -> ImmNil (tag, free_vars)
  in
  let (AProgram (types, body, t)) = prog in
  let empty_types = List.map (map_tag_T (fun tag -> (tag, StringSet.empty))) types in
  AProgram (empty_types, cacheA body, (t, StringSet.empty))
;;

(* The return type is a pair of the aexpr, augmented with (tag, free_vars, live vars), and the Live_out of the following expression. *)
let rec live_in_exp (e : (tag * StringSet.t) aexpr) :
    (tag * StringSet.t * StringSet.t) aexpr * StringSet.t =
  let get_live_vars metadata =
    let _, _, live_vars = metadata in
    live_vars
  in
  let combine_live_vars metadata_list =
    let live_vars_list = List.map get_live_vars metadata_list in
    List.fold_left StringSet.union StringSet.empty live_vars_list
  in
  let rec helpA aexpr live_out : (tag * StringSet.t * StringSet.t) aexpr * StringSet.t =
    match aexpr with
    | ALet (name, value, body, (tag, free_vars)) ->
        let helped_a_ed_body, live_out_body = helpA body live_out in
        let _, free_vars_body, live_in_body = get_metadata_A helped_a_ed_body in
        let help_c_ed_value, _ = helpC value live_in_body in
        let _, free_vars_value, _ = get_metadata_C help_c_ed_value in
        let combined_live_vars =
          List.fold_left StringSet.union StringSet.empty
            [free_vars_value; free_vars_body; live_out_body; live_out]
        in
        ( ALet
            ( name,
              help_c_ed_value,
              helped_a_ed_body,
              (tag, free_vars, StringSet.diff combined_live_vars (StringSet.of_list [name])) ),
          live_in_body )
    | ACExpr cexpr ->
        let stuff, stuff2 = helpC cexpr live_out in
        (ACExpr stuff, stuff2)
    | ASeq (fst, snd, (tag, free_vars)) ->
        let helped_a_snd, _ = helpA snd live_out in
        let _, free_vars_snd, live_in_snd = get_metadata_A helped_a_snd in
        let helped_c_fst, _ = helpC fst live_in_snd in
        let _, free_vars_fst, _ = get_metadata_C helped_c_fst in
        let combined_live_vars =
          List.fold_left StringSet.union StringSet.empty [free_vars_fst; free_vars_snd; live_in_snd]
        in
        (ASeq (helped_c_fst, helped_a_snd, (tag, free_vars, combined_live_vars)), live_in_snd)
    | ALetRec (bindings, body, (tag, free_vars)) ->
        let helpC c = helpC c live_out in
        let names, lambdas = List.split bindings in
        let helped_lambdas, _ = List.split (List.map helpC lambdas) in
        let new_bindings = List.combine names helped_lambdas in
        let helped_a_ed_body, _ = helpA body live_out in
        let live_vars_lambdas = combine_live_vars (List.map get_metadata_C helped_lambdas) in
        let _, free_vars_body, live_in_body = get_metadata_A helped_a_ed_body in
        ( ALetRec
            ( new_bindings,
              helped_a_ed_body,
              ( tag,
                free_vars,
                StringSet.diff
                  (StringSet.union live_vars_lambdas free_vars_body)
                  (StringSet.of_list names) ) ),
          live_in_body )
  and helpC cexpr live_out : (tag * StringSet.t * StringSet.t) cexpr * StringSet.t =
    let helpA a = helpA a live_out in
    let helpI i = helpI i live_out in
    match cexpr with
    | CIf (c, t, f, (tag, free_vars)) ->
        let cond_imm, _ = helpI c in
        let thn_a, _ = helpA t in
        let els_a, _ = helpA f in
        let live_vars_in_subexprs =
          combine_live_vars (get_metadata_I cond_imm :: List.map get_metadata_A [thn_a; els_a])
        in
        let live_in = StringSet.union free_vars live_vars_in_subexprs in
        (CIf (cond_imm, thn_a, els_a, (tag, free_vars, live_in)), live_out)
    | CLambda (args, body, (tag, free_vars)) ->
        (* Treat as a standalone program *)
        let body_a, _ = live_in_exp body in
        let arg_set = StringSet.of_list args in
        let live_in = StringSet.diff free_vars arg_set in
        (CLambda (args, body_a, (tag, free_vars, live_in)), live_out)
    | CPrim1 (op, i, (tag, free_vars)) ->
        let imm, _ = helpI i in
        let _, _, imm_live_in = get_metadata_I imm in
        let live_in = StringSet.union free_vars imm_live_in in
        (CPrim1 (op, imm, (tag, free_vars, live_in)), live_out)
    | CPrim2 (op, i1, i2, (tag, free_vars)) ->
        let imm1, _ = helpI i1 in
        let imm2, _ = helpI i2 in
        let live_in_imms = combine_live_vars (List.map get_metadata_I [imm1; imm2]) in
        let live_in = StringSet.union free_vars live_in_imms in
        (CPrim2 (op, imm1, imm2, (tag, free_vars, live_in)), live_out)
    | CShortCircuit (op, left, right, (tag, free_vars)) ->
        let left_imm, _ = helpI left in
        let right_a, _ = helpA right in
        let live_vars_in_subexprs =
          combine_live_vars [get_metadata_I left_imm; get_metadata_A right_a]
        in
        let live_in = StringSet.union free_vars live_vars_in_subexprs in
        (CShortCircuit (op, left_imm, right_a, (tag, free_vars, live_in)), live_out)
    | CApp (func, args, call_type, (tag, free_vars)) ->
        let func_imm, _ = helpI func in
        let arg_pairs = List.map helpI args in
        let arg_imms, _ = List.split arg_pairs in
        let live_var_imms = combine_live_vars (List.map get_metadata_I (func_imm :: arg_imms)) in
        let live_in = StringSet.union free_vars live_var_imms in
        (CApp (func_imm, arg_imms, call_type, (tag, free_vars, live_in)), live_out)
    | CTuple (vals, (tag, free_vars)) ->
        let val_pairs = List.map helpI vals in
        let val_imms, _ = List.split val_pairs in
        let live_var_imms = combine_live_vars (List.map get_metadata_I val_imms) in
        let live_in = StringSet.union free_vars live_var_imms in
        (CTuple (val_imms, (tag, free_vars, live_in)), live_out)
    | CGetItem (t, idx, (tag, free_vars)) ->
        let tuple_imm, _ = helpI t in
        let idx_imm, _ = helpI idx in
        let live_in_imms = combine_live_vars (List.map get_metadata_I [tuple_imm; idx_imm]) in
        let live_in = StringSet.union free_vars live_in_imms in
        (CGetItem (tuple_imm, idx_imm, (tag, free_vars, live_in)), live_out)
    | CSetItem (t, idx, v, (tag, free_vars)) ->
        let tuple_imm, _ = helpI t in
        let idx_imm, _ = helpI idx in
        let val_imm, _ = helpI v in
        let live_in_imms =
          combine_live_vars (List.map get_metadata_I [tuple_imm; idx_imm; val_imm])
        in
        let live_in = StringSet.union free_vars live_in_imms in
        (CGetItem (tuple_imm, idx_imm, (tag, free_vars, live_in)), live_out)
    | CImmExpr i ->
        let expr, live_out = helpI i in
        (CImmExpr expr, live_out)
    | CVariant (name, vals, (tag, free_vars)) ->
        let vals_imms = List.map helpI vals in
        let imms, _ = List.split vals_imms in
        let live_var_imms = combine_live_vars (List.map get_metadata_I imms) in
        (CVariant (name, imms, (tag, free_vars, live_var_imms)), live_out)
    | CMatch (e, branches, (tag, free_vars)) ->
        let e_imm, _ = helpI e in
        let branch_bodies = List.map (fun (_, _, body) -> body) branches in
        let helped_branch_bodies = List.map helpA branch_bodies in
        let helped_branch_bodies, _ = List.split helped_branch_bodies in
        let live_vars_in_sub_exprs =
          combine_live_vars (get_metadata_I e_imm :: List.map get_metadata_A helped_branch_bodies)
        in
        let replace_body (name, args, _) body = (name, args, body) in
        let recombined_branches = List.map2 replace_body branches helped_branch_bodies in
        (CMatch (e_imm, recombined_branches, (tag, free_vars, live_vars_in_sub_exprs)), live_out)
  and helpI immexpr live_out : (tag * StringSet.t * StringSet.t) immexpr * StringSet.t =
    let _, free_vars = get_metadata_I immexpr in
    let live_in = StringSet.union live_out free_vars in
    match immexpr with
    | ImmNum (num, (tag, free_vars)) -> (ImmNum (num, (tag, free_vars, live_in)), live_out)
    | ImmBool (value, (tag, free_vars)) -> (ImmBool (value, (tag, free_vars, live_in)), live_out)
    | ImmNil (tag, free_vars) -> (ImmNil (tag, free_vars, live_in), live_out)
    | ImmId (id, (tag, free_vars)) -> (ImmId (id, (tag, free_vars, live_in)), live_out)
  in
  helpA e StringSet.empty
;;

let live_in_prog p =
  let (AProgram (types, body, (tag, _))) = p in
  let bleh = fst (live_in_exp body) in
  let types =
    List.map (map_tag_T (fun (tag, _) -> (tag, StringSet.empty, StringSet.empty))) types
  in
  AProgram (types, bleh, (tag, StringSet.empty, StringSet.empty))
;;

(* IMPLEMENT THE BELOW *)
(* tree-fold that looks at the live set at each expression
connects live variables in the same live set to produce the interference graph, 
or something like that *)
let interfere (e : (tag * StringSet.t * StringSet.t) aexpr) (names_to_ignore : StringSet.t) : grapht
    =
  let add_nodes g (nodes : string list) = List.fold_left add_node g nodes in
  let filter_lives live_in_expr =
    let live_in_expr = StringSet.diff live_in_expr names_to_ignore in
    StringSet.elements live_in_expr
  in
  let connect_nodes_to_nodes g nodes1 nodes2 =
    List.fold_left (fun g v1 -> add_edges_one_to_many g v1 nodes2) g nodes1
  in
  let connect_nodes_to_eachother g nodes = connect_nodes_to_nodes g nodes nodes in
  let rec helpA a g : grapht =
    match a with
    | ACExpr cexpr -> helpC cexpr g
    | ASeq (before, next, (_, _, _)) ->
        let g = helpC before g in
        let _, _, live_in_snd = get_metadata_A next in
        let live_in_snd = StringSet.diff live_in_snd names_to_ignore in
        let live_in_snd = StringSet.elements live_in_snd in
        let g = List.fold_left (fun g v1 -> add_edges_one_to_many g v1 live_in_snd) g live_in_snd in
        helpA next g
    | ALet (name, expr, next, (_, _, _)) ->
        let _, _, live_in_expr = get_metadata_C expr in
        let _, _, live_in_body = get_metadata_A next in
        let live_in_expr = filter_lives live_in_expr in
        let live_in_body = filter_lives live_in_body in
        let g = helpC expr g in
        let g = add_nodes g (name :: (live_in_body @ live_in_expr)) in
        let g = add_edges_one_to_many g name live_in_body in
        let g = connect_nodes_to_eachother g live_in_expr in
        let g = connect_nodes_to_eachother g live_in_body in
        helpA next g
    | ALetRec (bindings, body, _) ->
        let names, lambdas = List.split bindings in
        let lambda_metadata = List.map get_metadata_C lambdas in
        let lambda_free_vars = List.map (fun (_, frees, _) -> frees) lambda_metadata in
        let lambda_free_vars = List.fold_left StringSet.union StringSet.empty lambda_free_vars in
        let _, _, live_in_body = get_metadata_A body in
        let lambda_frees_and_live_in_body =
          List.concat (List.map StringSet.elements [lambda_free_vars; live_in_body])
        in
        (* names to frees and body *)
        let g = add_nodes g names in
        let g = add_nodes g lambda_frees_and_live_in_body in
        let g = connect_nodes_to_nodes g names lambda_frees_and_live_in_body in
        (* names to names *)
        let g = connect_nodes_to_eachother g names in
        helpA body g
  (* the live set doesn't change except for the following cexpr cases (?)  *)
  and helpC c g : grapht =
    match c with
    | CIf (_, thn, els, (_, _, _)) -> helpA els (helpA thn g)
    | CShortCircuit (_, _, next, (_, _, _)) -> helpA next g
    (* | CLambda (_, _, (_, free_vars, _)) -> g *)
    | _ -> g
  in
  helpA e Graph.empty
;;

let color_graph (g : grapht) (init_env : arg name_envt) : arg name_envt =
  let find_lowest_degree_vertex vertices graph =
    let rec find_lowest_degree_vertex vertices lowest =
      match vertices with
      | [] -> lowest
      | first :: rest ->
          let first_length = List.length (get_neighbors graph first) in
          let lowest_length = List.length (get_neighbors graph lowest) in
          let new_lowest =
            if first_length < lowest_length then
              first
            else
              lowest
          in
          find_lowest_degree_vertex rest new_lowest
    in
    match vertices with
    | [] -> raise (InternalCompilerError "Graph must have at least one vertex")
    | first :: rest -> find_lowest_degree_vertex rest first
  in
  let rec initialize_worklist g =
    if Graph.is_empty g then
      []
    else
      let vertices = get_vertices g in
      let lowest = find_lowest_degree_vertex vertices g in
      let new_graph = remove_vertex g lowest in
      initialize_worklist new_graph @ [lowest]
  in
  let rec do_coloring
      (worklist : string list)
      (colors_so_far : int name_envt)
      (all_colors : IntSet.t) =
    match worklist with
    | [] -> colors_so_far
    | first :: rest ->
        let neighbors = Graph.find first g in
        let colored_neighbors =
          StringSet.filter (fun name -> List.mem_assoc name colors_so_far) neighbors
        in
        let colored_neighbors_list = StringSet.elements colored_neighbors in
        let neighbor_colors =
          List.map (fun name -> find colors_so_far name) colored_neighbors_list
        in
        let neighbor_colors_set = IntSet.of_list neighbor_colors in
        let unused_colors = IntSet.diff all_colors neighbor_colors_set in
        if IntSet.is_empty unused_colors then
          let new_color = IntSet.cardinal all_colors in
          let new_all_colors = IntSet.add new_color all_colors in
          do_coloring rest ((first, new_color) :: colors_so_far) new_all_colors
        else
          let min_color = IntSet.min_elt unused_colors in
          do_coloring rest ((first, min_color) :: colors_so_far) all_colors
  in
  let color_to_arg color =
    if color < List.length usable_registers then
      Reg (List.nth usable_registers color)
    else
      let offset = color - List.length usable_registers + 1 in
      RegOffset (-offset, RBP)
  in
  let worklist = initialize_worklist g in
  let coloring = do_coloring worklist [] IntSet.empty in
  let names, colors = List.split coloring in
  let args = List.map color_to_arg colors in
  let colored_args = List.combine names args in
  colored_args @ init_env
;;

let merge_envs (envs : arg name_envt tag_envt) : arg name_envt tag_envt =
  let tags = List.map fst envs in
  let uniq_tags = List.sort_uniq compare tags in
  let has_tag tag (env_tag, _) = tag = env_tag in
  let get_env_for_tag tag =
    let tag_envs = List.filter (has_tag tag) envs in
    let envs = List.map snd tag_envs in
    let env = List.flatten envs in
    (tag, env)
  in
  let envs_for_tags : arg name_envt tag_envt = List.map get_env_for_tag uniq_tags in
  envs_for_tags
;;

let register_allocation (prog : tag aprogram) : tag aprogram * arg name_envt tag_envt =
  let rec register_allocation_lambda
      ?name
      (args : string list)
      (body : (tag * StringSet.t * StringSet.t) aexpr)
      (lambda_tag : tag) =
    let args, args_offset =
      if Option.is_some name then
        (Option.get name :: args, 2)
      else
        (args, 3)
    in
    let arg_binds : arg name_envt =
      List.mapi (fun idx arg -> (arg, RegOffset (args_offset + idx, RBP))) args
    in
    let interference_graph = interfere body (StringSet.of_list args) in
    let color_graph = color_graph interference_graph [] in
    let lambda_env = [(lambda_tag, color_graph @ arg_binds)] in
    let inner_envs = register_allocation_A body in
    merge_envs (lambda_env @ inner_envs)
  and register_allocation_A (aexpr : (tag * StringSet.t * StringSet.t) aexpr) :
      arg name_envt tag_envt =
    match aexpr with
    | ACExpr cexpr -> register_allocation_C cexpr
    | ALet (_, expr, body, _) -> merge_envs (register_allocation_C expr @ register_allocation_A body)
    | ASeq (fst, snd, _) -> merge_envs (register_allocation_C fst @ register_allocation_A snd)
    | ALetRec (bindings, body, _) ->
        let handle_binding (name, lambda) =
          match lambda with
          | CLambda (args, body, (tag, _, _)) -> register_allocation_lambda ~name args body tag
          | _ -> raise (InternalCompilerError "Letrec bindings should be lambdas")
        in
        let bind_envs = List.map handle_binding bindings in
        let body_env = register_allocation_A body in
        merge_envs (body_env @ List.concat bind_envs)
  and register_allocation_C (cexpr : (tag * StringSet.t * StringSet.t) cexpr) =
    match cexpr with
    | CIf (_, thn, els, _) -> merge_envs (register_allocation_A thn @ register_allocation_A els)
    | CShortCircuit (_, _, right, _) -> register_allocation_A right
    | CLambda (args, body, (tag, _, _)) -> register_allocation_lambda args body tag
    | CMatch (_, branches, _) ->
        let branch_bodies = List.map (fun (_, _, body) -> body) branches in
        merge_envs (List.concat (List.map register_allocation_A branch_bodies))
    | _ -> []
  in
  let free_vars = free_vars_cache prog in
  let live_vars = live_in_prog free_vars in
  let (AProgram (_, body, (tag, _, _))) = live_vars in
  let interference_graph = interfere body StringSet.empty in
  let color_graph = color_graph interference_graph [] in
  let ocsh_env = [(tag, color_graph)] in
  let other_envs = register_allocation_A body in
  let final_env = merge_envs (ocsh_env @ other_envs) in
  (* let print_env (tag, env) =
    print_endline (sprintf "Env %d" tag);
    print_env_names env
  in *)
  (prog, final_env)
;;

(* The aprogram cannot be retagged after this. *)
let naive_stack_allocation (prog : tag aprogram) : tag aprogram * arg name_envt tag_envt =
  let tag_ref next_ref =
    next_ref := !next_ref + 1;
    !next_ref
  in
  let rec stack_allocation_lambda ?name (args : string list) (body : tag aexpr) (lambda_tag : tag) =
    let new_next = ref 0 in
    let args, args_offset =
      if Option.is_some name then
        (Option.get name :: args, 2)
      else
        (args, 3)
    in
    let create_bind_for_name name = (name, RegOffset (-tag_ref new_next, RBP)) in
    let free_vars = free_vars body in
    let arg_binds = List.mapi (fun idx arg -> (arg, RegOffset (args_offset + idx, RBP))) args in
    let free_vars_binds = List.map create_bind_for_name free_vars in
    let arg_env : arg name_envt tag_envt = [(lambda_tag, arg_binds)] in
    let free_var_env : arg name_envt tag_envt = [(lambda_tag, free_vars_binds)] in
    let body_env = stack_allocation_aexpr body new_next lambda_tag in
    arg_env @ free_var_env @ body_env
  and stack_allocation_cexpr (ce : tag cexpr) (next : int ref) (current_env : tag) :
      arg name_envt tag_envt =
    match ce with
    | CIf (_, thn, els, _) ->
        let fake_next1 = ref !next in
        let fake_next2 = ref !next in
        let env =
          stack_allocation_aexpr thn fake_next1 current_env
          @ stack_allocation_aexpr els fake_next2 current_env
        in
        next := max !fake_next1 !fake_next2;
        env
    | CShortCircuit (_, _, right, _) -> stack_allocation_aexpr right next current_env
    | CLambda (args, body, new_env_tag) -> stack_allocation_lambda args body new_env_tag
    | CMatch (_, branches, _) ->
        let allocate_branches branches =
          let next_clones = List.map (fun _ -> ref !next) branches in
          let zipped = List.combine next_clones branches in
          let allocate_each_branch =
           fun (next, (_, args, body)) ->
            let create_bind_for_arg name = (name, RegOffset (-tag_ref next, RBP)) in
            let env_additions = List.map create_bind_for_arg args in
            [(current_env, env_additions)] @ stack_allocation_aexpr body next current_env
          in
          let allocation = List.map allocate_each_branch zipped in
          let max_next = List.fold_left max (-1) (List.map (fun next -> !next) next_clones) in
          next := max_next;
          List.flatten allocation
        in
        allocate_branches branches
    | _ -> []
  and stack_allocation_aexpr (e : tag aexpr) (next : int ref) (current_env : tag) :
      arg name_envt tag_envt =
    match e with
    | ACExpr cexpr -> stack_allocation_cexpr cexpr next current_env
    | ASeq (fst, snd, _) ->
        let fake_next1 = ref !next in
        let fake_next2 = ref !next in
        let env =
          stack_allocation_cexpr fst fake_next1 current_env
          @ stack_allocation_aexpr snd fake_next2 current_env
        in
        next := max !fake_next1 !fake_next2;
        env
    | ALet (name, binding, body, _) ->
        let binding_allocations = stack_allocation_cexpr binding next current_env in
        let name_allocation = [(current_env, [(name, RegOffset (-tag_ref next, RBP))])] in
        let body_allocations = stack_allocation_aexpr body next current_env in
        binding_allocations @ name_allocation @ body_allocations
    | ALetRec (bindings, body, _) ->
        let allocate_binding (name, func) =
          match func with
          | CLambda (args, body, new_env_tag) ->
              let name_allocation = [(current_env, [(name, RegOffset (-tag_ref next, RBP))])] in
              let func_allocations = stack_allocation_lambda ~name args body new_env_tag in
              name_allocation @ func_allocations
          | _ -> raise (InternalCompilerError "All let rec bindings should be lambdas")
        in
        let bindings_allocations = List.concat (List.map allocate_binding bindings) in
        let body_allocations = stack_allocation_aexpr body next current_env in
        bindings_allocations @ body_allocations
  in
  let (AProgram (_, body, tag)) = prog in
  let next = ref 0 in
  let unorganized_envs = stack_allocation_aexpr body next tag in
  let unorganized_envs = unorganized_envs @ [(tag, [])] in
  let organized_envs = merge_envs unorganized_envs in
  (prog, organized_envs)
;;

let get_first_n_elements list n =
  let rec get_first_n_elements list acc n =
    match (n, list) with
    | 0, _ -> (acc, list)
    | _, first :: rest -> get_first_n_elements rest (acc @ [first]) (n - 1)
    | _, [] -> (acc, [])
  in
  get_first_n_elements list [] n
;;

let add_args_to_env (args : string list) (env : arg name_envt) : arg name_envt =
  let rec add_args_to_env args offset env =
    match args with
    | [] -> env
    | first :: rest -> add_args_to_env rest (offset + 1) ((first, RegOffset (offset, RBP)) :: env)
  in
  add_args_to_env args 3 env
;;

(** Possible weird stack lookup cases: Free variable has deepest stack address, so we generate extra stack space. *)
let stack_setup_pushes (anfed : tag aexpr) (env : arg name_envt tag_envt) (current_env : tag) :
    instruction list =
  let num_vars = deepest_stack anfed env current_env in
  let num_vars =
    if num_vars mod 2 == 1 then
      num_vars
    else
      num_vars + 1
  in
  [IPush (Reg RBP); IMov (Reg RBP, Reg RSP)] @ replicate (IPush (Const 0L)) num_vars
;;

(* let free_var_env (free_vars : string list) (anfed : tag aexpr) (env : arg name_envt) : arg name_envt
    =
  let num_vars = deepest_stack anfed env in
  let free_var_env =
    List.mapi (fun idx name -> (name, RegOffset (-(idx + 1 + num_vars), RBP))) free_vars
  in
  free_var_env @ env
;; *)

(** This function generates the code for moving free variables from the function tuple, which is the first argument, to the stack *)
let move_free_vars (free_vars : string list) (env : arg name_envt) : instruction list =
  if List.length free_vars == 0 then
    []
  else
    let fun_tuple_location = first_function_arg in
    let free_var_moves =
      List.mapi
        (fun idx var ->
          [ IMov (Reg scratch_reg, RegOffset (idx, RAX));
            IMov ((try List.assoc var env with _ -> failwith "HELL"), Reg scratch_reg) ] )
        free_vars
    in
    [ IMov (Reg RAX, fun_tuple_location);
      ISub (Reg RAX, Const closure_tag);
      IAdd (Reg RAX, Const (Int64.of_int (word_size * 3))) ]
    @ List.concat free_var_moves
    @ [ILineComment "done copying free-vars"]
;;

let qword_const int_value = Sized (QWORD_PTR, Const (Int64.of_int int_value))

let move_const_to_arg arg num =
  [IMov (Reg scratch_reg, qword_const num); IMov (arg, Reg scratch_reg)]
;;

let add_number_to_register reg num =
  [IMov (Reg scratch_reg, qword_const num); IAdd (Reg reg, Reg scratch_reg)]
;;

let jump_not_type mask tag imm not_type_label =
  [ IMov (Reg RAX, imm);
    IAnd (Reg RAX, HexConst mask);
    ICmp (Reg RAX, HexConst tag);
    IMov (Reg RAX, imm);
    IJnz (Label not_type_label) ]
;;

let jump_not_num = jump_not_type num_tag_mask num_tag

let jump_not_bool = jump_not_type bool_tag_mask bool_tag

let jump_not_tuple = jump_not_type tuple_tag_mask tuple_tag

let jump_not_func = jump_not_type closure_tag_mask closure_tag

let preserve_temp_registers = List.map (fun reg -> IPush (Reg reg)) usable_registers

let cleanup_temp_registers = List.map (fun reg -> IPop (Reg reg)) (List.rev usable_registers)

(* assumes the heap pointer is the .... *)

let rec compile_fun_body
    (name : string)
    (free_vars : string list)
    (body : tag aexpr)
    (env : arg name_envt tag_envt)
    (current_env : tag)
    (type_env : tag name_envt) =
  let lookup_env = try List.assoc current_env env with _ -> failwith "NEWERR" in
  let stack_setup = stack_setup_pushes body env current_env in
  let free_var_moves = move_free_vars free_vars lookup_env in
  let compiled_body = compile_aexpr body env current_env type_env in
  let stack_cleanup = [IMov (Reg RSP, Reg RBP); IPop (Reg RBP)] in
  ([ILabel name], stack_setup @ free_var_moves @ compiled_body @ stack_cleanup @ [IRet])

and request_heap_size size =
  compile_native_fun "?try_gc" [Reg heap_reg; qword_const size; Reg RBP; Reg RSP]
  @ [ IMov (Reg heap_reg, Reg RAX);
      IMov (Reg scratch_reg, qword_const size);
      IAdd (Reg heap_reg, Reg scratch_reg) ]

and compile_anonymous_fun (body : tag cexpr) (env : arg name_envt tag_envt) current_env type_env :
    instruction list =
  match body with
  | CLambda (args, func_body, tag) ->
      let lookup_env = try List.assoc current_env env with _ -> failwith "NEWERR" in
      let free_vars = free_vars (ACExpr body) in
      let free_var_args =
        List.map
          (fun var -> try List.assoc var lookup_env with _ -> failwith "BLABLJASDHLJH")
          free_vars
      in
      let lambda_label = sprintf "lambda_%d" tag in
      let done_label = sprintf "done_%d" tag in
      let _, body = compile_fun_body lambda_label free_vars func_body env tag type_env in
      let arity = List.length args in
      let num_free_vars = List.length free_vars in
      let all_closure_data =
        [qword_const (2 * arity); Label lambda_label; qword_const num_free_vars] @ free_var_args
      in
      let populate_closure_data = compile_heap_block all_closure_data closure_tag in
      [IJmp (Label done_label)] @ [ILabel lambda_label] @ body @ [ILabel done_label]
      @ populate_closure_data
  | _ -> raise (InternalCompilerError "Compile_anonymous_fun only takes lambdas")

and compile_heap_block (elements : arg list) (type_tag : Int64.t) : instruction list =
  let size = List.length elements in
  let maybe_padded_size =
    if size mod 2 == 1 then
      size + 1
    else
      size
  in
  let allocate_heap_space = request_heap_size (maybe_padded_size * word_size) in
  let populate_data =
    List.concat
      (List.mapi
         (fun idx arg -> [IMov (Reg scratch_reg, arg); IMov (RegOffset (idx, RAX), Reg scratch_reg)])
         elements )
  in
  allocate_heap_space @ populate_data @ add_number_to_register RAX (Int64.to_int type_tag)

and compile_tuple (elements : tag immexpr list) env tag =
  let imms = List.map (fun imm -> compile_imm imm env tag) elements in
  let size = List.length elements in
  compile_heap_block (qword_const (2 * size) :: imms) tuple_tag

(** much like a tuple, generate instructions to store in heap memory a custom user type in the shape 
  [variant_tag, num elements, element1, element2, ...] 
  YOU SHOULD PROBABLY ABSTRACT THIS WITH COMPILE_TUPLE*)
and compile_variant variant_name (elements : tag immexpr list) env tag (type_env : tag name_envt) =
  let specific_variant_tag = find type_env variant_name in
  let imms = List.map (fun imm -> compile_imm imm env tag) elements in
  compile_heap_block
    ([qword_const specific_variant_tag; qword_const (2 * List.length elements)] @ imms)
    variant_tag

and compile_named_fun
    (fun_name : string)
    (body : tag cexpr)
    (env : arg name_envt tag_envt)
    (type_env : tag name_envt) : instruction list * instruction list =
  let free_vars = free_vars (ACExpr body) in
  let free_vars = List.filter (fun s -> s != fun_name) free_vars in
  match body with
  | CLambda (_, func_body, tag) -> compile_fun_body fun_name free_vars func_body env tag type_env
  | _ -> raise (InternalCompilerError "compile_fun should receive a lambda")

and compile_fun_group
    (functions : (string * tag cexpr) list)
    (tag : tag)
    (env : arg name_envt tag_envt)
    (current_env : tag)
    (type_env : tag name_envt) : instruction list =
  let fun_size (name, lambda) =
    (* Arity + code pointer + num free + #free *)
    let free_vars = free_vars (ACExpr lambda) in
    let free_vars = List.filter (fun s -> s != name) free_vars in
    let size = 3 + List.length free_vars in
    if size mod 2 == 1 then
      size + 1
    else
      size
  in
  let sizes = List.map fun_size functions in
  let total_words = List.fold_left ( + ) 0 sizes in
  let total_size = word_size * total_words in
  let compile_function (name, lambda) = compile_named_fun name lambda env type_env in
  let join (prelude, body) = prelude @ body in
  let compiled_functions = List.concat (List.map join (List.map compile_function functions)) in
  let lookup_env = try List.assoc current_env env with _ -> failwith "NEWERR" in
  let setup_func_local func =
    let name, _ = func in
    let local_location = try List.assoc name lookup_env with _ -> failwith "LOLOLOL" in
    [ IMov (local_location, Reg RAX);
      IMov (Reg scratch_reg, Const 5L);
      IAdd (local_location, Reg scratch_reg);
      IAdd (Reg RAX, Const (Int64.of_int (fun_size func * word_size))) ]
  in
  let setup_func_locals = List.concat (List.map setup_func_local functions) in
  let setup_func_tuple (name, lambda) =
    match lambda with
    | CLambda (args, _, _) ->
        let free_vars = free_vars (ACExpr lambda) in
        let free_vars = List.filter (fun s -> s != name) free_vars in
        let arity = List.length args in
        let num_free_vars = List.length free_vars in
        let free_var_tup_setups =
          List.concat
            (List.mapi
               (fun idx name ->
                 [ IMov
                     ( Reg scratch_reg,
                       try List.assoc name lookup_env
                       with _ ->
                         print_endline "ENV:";
                         print_env_names lookup_env;
                         print_endline "NAME";
                         print_endline name;
                         failwith "mole" );
                   IMov (RegOffset (3 + idx, RAX), Reg scratch_reg) ] )
               free_vars )
        in
        [ IMov (Reg RAX, try List.assoc name lookup_env with _ -> failwith "double");
          ISub (Reg RAX, Sized (QWORD_PTR, Const 5L));
          IMov (Reg scratch_reg, Sized (QWORD_PTR, Const (Int64.of_int (2 * arity))));
          IMov (RegOffset (0, RAX), Reg scratch_reg);
          IMov (Reg scratch_reg, Sized (QWORD_PTR, Label name));
          IMov (RegOffset (1, RAX), Reg scratch_reg);
          IMov (Reg scratch_reg, Sized (QWORD_PTR, Const (Int64.of_int num_free_vars)));
          IMov (RegOffset (2, RAX), Reg scratch_reg) ]
        @ free_var_tup_setups
    | _ -> failwith ""
  in
  let setup_func_tuples = List.concat (List.map setup_func_tuple functions) in
  [IJmp (Label (sprintf "done_%d" tag))]
  @ compiled_functions
  @ [ILabel (sprintf "done_%d" tag)]
  @ request_heap_size total_size
  @ setup_func_locals
  @ setup_func_tuples

and compile_aexpr
    (e : tag aexpr)
    (env : arg name_envt tag_envt)
    (current_env : tag)
    (type_env : tag name_envt) : instruction list =
  match e with
  | ALet (name, bind, body, _) ->
      let prelude = compile_cexpr bind env current_env type_env in
      let body = compile_aexpr body env current_env type_env in
      let lookup_env = try List.assoc current_env env with _ -> failwith "NEWERR" in
      prelude @ [IMov ((try find lookup_env name with _ -> failwith "ERR 1"), Reg RAX)] @ body
  | ACExpr cexpr -> compile_cexpr cexpr env current_env type_env
  | ASeq (fst, snd, _) ->
      compile_cexpr fst env current_env type_env @ compile_aexpr snd env current_env type_env
  | ALetRec (bindings, body, tag) ->
      compile_fun_group bindings tag env current_env type_env
      @ compile_aexpr body env current_env type_env

and compile_if
    (cond : tag immexpr)
    (thn : tag aexpr)
    (els : tag aexpr)
    (tag : tag)
    (env : arg name_envt tag_envt)
    current_env
    (type_env : tag name_envt) =
  let cond_imm = compile_imm cond env current_env in
  let thn_instructions = compile_aexpr thn env current_env type_env in
  let els_instructions = compile_aexpr els env current_env type_env in
  let is_true_label = sprintf "is_true_%d" tag in
  let done_label = sprintf "done_%d" tag in
  let check_cond_bool = jump_not_bool cond_imm err_IF_NOT_BOOL in
  let check_cond_true =
    [IMov (Reg scratch_reg, const_true); ICmp (Reg RAX, Reg scratch_reg); IJz (Label is_true_label)]
  in
  let skip_true_instructions = [IJmp (Label done_label); ILabel is_true_label] in
  check_cond_bool @ check_cond_true @ els_instructions @ skip_true_instructions @ thn_instructions
  @ [ILabel done_label]

and compile_prim1 (op : prim1) (expr : tag immexpr) (tag : tag) env current_env =
  let imm = compile_imm expr env current_env in
  let done_label = sprintf "done_%d" tag in
  let true_if_type is_not_type_label =
    [ IMov (Reg RAX, const_true);
      IJmp (Label done_label);
      ILabel is_not_type_label;
      IMov (Reg RAX, const_false);
      ILabel done_label ]
  in
  let is_type_instructions jump_if_not_type label =
    let is_not_type_label = sprintf "%s_%d" label tag in
    jump_if_not_type imm is_not_type_label @ true_if_type is_not_type_label
  in
  let arith_op instruction =
    jump_not_num imm err_ARITH_NOT_NUM @ [instruction; IJo (Label err_OVERFLOW)]
  in
  let logic_op operation_instructions =
    jump_not_bool imm err_LOGIC_NOT_BOOL @ operation_instructions
  in
  match op with
  | Add1 -> arith_op (IAdd (Reg RAX, Const 2L))
  | Sub1 -> arith_op (ISub (Reg RAX, Const 2L))
  | IsNum -> is_type_instructions jump_not_num "is_not_num"
  | IsBool -> is_type_instructions jump_not_bool "is_not_bool"
  | IsTuple -> is_type_instructions jump_not_tuple "is_not_tuple"
  | Not -> logic_op [IMov (Reg scratch_reg, bool_mask); IXor (Reg RAX, Reg scratch_reg)]
  | PrintStack ->
      [ IMov (Reg RDI, imm);
        IMov (Reg RSI, Reg RSP);
        IMov (Reg RDX, Reg RBP);
        IMov (Reg RCX, Const Int64.zero);
        ICall (Label "printStack") ]

and compile_prim2
    (op : cprim2)
    (expr1 : tag immexpr)
    (expr2 : tag immexpr)
    (tag : tag)
    env
    current_env =
  let imm1 = compile_imm expr1 env current_env in
  let imm2 = compile_imm expr2 env current_env in
  let done_label = sprintf "done_%d" tag in
  (* Leaves imm1 in RAX, imm2 in scratch_reg *)
  let move_imms_to_registers = [IMov (Reg RAX, imm1); IMov (Reg scratch_reg, imm2)] in
  let validate_nums error_label =
    let validate_num1 = jump_not_num imm1 error_label in
    let validate_num2 = jump_not_num imm2 error_label in
    validate_num1 @ validate_num2
  in
  (* arithmetic ops assumes the left operand is in RAX and the right operand is in scratch_reg *)
  let arithmetic_op arith_instructions =
    let check_num_tags = validate_nums err_ARITH_NOT_NUM in
    let check_overflow = [IJo (Label err_OVERFLOW)] in
    check_num_tags @ move_imms_to_registers @ arith_instructions @ check_overflow
  in
  (* jump constructor only takes in jg, jge, jl, jle *)
  (* Check type of imm2 first so that we can move it to r11 and leave imm1 in rax *)
  let compare_values comparison_name (jump_constructor : string -> instruction) =
    let comparison_label = sprintf "%s_%d" comparison_name tag in
    move_imms_to_registers
    @ [ ICmp (Reg RAX, Reg scratch_reg);
        jump_constructor comparison_label;
        IMov (Reg RAX, const_false);
        IJmp (Label done_label);
        ILabel comparison_label;
        IMov (Reg RAX, const_true);
        ILabel done_label ]
  in
  let compare_num comparison_name (jump_constructor : string -> instruction) =
    validate_nums err_COMP_NOT_NUM @ compare_values comparison_name jump_constructor
  in
  match op with
  | CPlus -> arithmetic_op [IAdd (Reg RAX, Reg scratch_reg)]
  | CMinus -> arithmetic_op [ISub (Reg RAX, Reg scratch_reg)]
  | CTimes -> arithmetic_op [ISar (Reg RAX, Const 1L); IMul (Reg RAX, Reg scratch_reg)]
  | CGreater -> compare_num "greater" (fun label -> IJg (Label label))
  | CGreaterEq -> compare_num "greater_eq" (fun label -> IJge (Label label))
  | CLess -> compare_num "less" (fun label -> IJl (Label label))
  | CLessEq -> compare_num "less_eq" (fun label -> IJle (Label label))
  | CEq -> compare_values "equals" (fun label -> IJz (Label label))
  | CCheckSize ->
      let valid_size = sprintf "valid_size_%d" tag in
      let validate_tuple = jump_not_tuple imm1 err_GET_NOT_TUPLE in
      let validate_idx = jump_not_num imm2 err_GET_NOT_NUM in
      validate_tuple @ validate_idx
      @ [ IMov (Reg RAX, imm1);
          IMov (Reg scratch_reg, Sized (QWORD_PTR, Const tuple_tag));
          ISub (Reg RAX, Reg scratch_reg);
          IMov (Reg RAX, RegOffset (0, RAX));
          IMov (Reg scratch_reg, imm2);
          ICmp (Reg RAX, Reg scratch_reg);
          IJz (Label valid_size);
          IMov (Reg scratch_reg, imm2);
          IJmp (Label err_WRONG_DESTRUCTURE_SIZE);
          ILabel valid_size;
          IMov (Reg RAX, imm1) ]

and compile_shortcircuit
    (op : shortcircuit)
    (expr1 : tag immexpr)
    (expr2 : tag aexpr)
    (tag : tag)
    env
    current_env
    (type_env : tag name_envt) =
  let imm = compile_imm expr1 env current_env in
  let done_label = sprintf "done_%d" tag in
  let short_circuit imm short_circuit_result =
    [ IMov (Reg RAX, imm);
      IMov (Reg scratch_reg, short_circuit_result);
      ICmp (Reg RAX, Reg scratch_reg);
      IJz (Label done_label) ]
  in
  let short_circuit_op op_name short_circuit_value =
    let op_label = sprintf "%s_%d" op_name tag in
    [ILabel op_label]
    @ jump_not_bool imm err_LOGIC_NOT_BOOL
    @ short_circuit imm short_circuit_value
    @ compile_aexpr expr2 env current_env type_env
    @ [IMov (Reg scratch_reg, Reg RAX)]
    @ jump_not_bool (Reg scratch_reg) err_LOGIC_NOT_BOOL
    @ [ILabel done_label]
  in
  match op with
  | CAnd -> short_circuit_op "and" const_false
  | COr -> short_circuit_op "or" const_true

and setup_func_args (args : arg list) (call_type : call_type) =
  let register_args, stack_args =
    match call_type with
    | Native -> get_first_n_elements args 6
    | Snake -> ([], args)
    | _ -> raise (InternalCompilerError "Only snake and native function calls can be compiled.")
  in
  let arg_pushes =
    List.map
      (fun arg -> [IMov (Reg scratch_reg, arg); IPush (Reg scratch_reg)])
      (List.rev stack_args)
  in
  let stack_pushes = List.concat arg_pushes in
  let padded_stack_pushes, num_args_pushed =
    let num_args = List.length stack_args in
    if num_args mod 2 == 1 then
      ([IPush (Const 0L)] @ stack_pushes, num_args + 1)
    else
      (stack_pushes, num_args)
  in
  let register_moves =
    List.mapi (fun idx arg -> IMov (Reg (List.nth first_six_args_registers idx), arg)) register_args
  in
  (register_moves @ padded_stack_pushes, num_args_pushed)

and compile_native_fun (name : string) (args : arg list) =
  let args_setup, number_args = setup_func_args args Native in
  preserve_temp_registers @ args_setup
  @ [ICall (Label name); IAdd (Reg RSP, Const (Int64.of_int (8 * number_args)))]
  @ cleanup_temp_registers

and compile_snake_fun (func : tag immexpr) (args : arg list) env current_env =
  let closure_imm = compile_imm func env current_env in
  let args_setup, number_args_pushed = setup_func_args (closure_imm :: args) Snake in
  preserve_temp_registers @ args_setup
  @ [ IMov (Reg RAX, closure_imm);
      IAdd (Reg RAX, Const 3L);
      ICall (RegOffset (0, RAX));
      IAdd (Reg RSP, Const (Int64.of_int (8 * number_args_pushed))) ]
  @ cleanup_temp_registers

and validate_tuple_idx_bounds (tuple_imm : arg) (idx_imm : arg) tuple_err num_err =
  let check_tuple_imm_is_tuple = jump_not_tuple tuple_imm tuple_err in
  let check_idx_imm_is_number = jump_not_num idx_imm num_err in
  let check_tuple_is_not_nil =
    [IMov (Reg RAX, tuple_imm); ICmp (Reg RAX, const_nil); IJe (Label err_NIL_DEREF)]
  in
  let check_idx_imm_positive =
    [ IMov (Reg scratch_reg, idx_imm);
      ICmp (Reg scratch_reg, Const 0L);
      IJl (Label err_GET_LOW_INDEX) ]
  in
  let check_idx_imm_within_bounds =
    [ IMov (Reg scratch_reg, idx_imm);
      ISar (Reg scratch_reg, Const 1L);
      IMov (Reg RAX, tuple_imm);
      ISub (Reg RAX, Const tuple_tag);
      IMov (Reg RAX, RegOffset (0, RAX));
      ISar (Reg RAX, Const 1L);
      ICmp (Reg scratch_reg, Reg RAX);
      IJge (Label err_GET_HIGH_INDEX) ]
  in
  check_tuple_imm_is_tuple @ check_idx_imm_is_number @ check_tuple_is_not_nil
  @ check_idx_imm_positive @ check_idx_imm_within_bounds

(* Moves the tuple immediate value into RAX and the index immediatey value into scratch_register *)
and setup_tuple_and_index (tuple_imm : arg) (idx_imm : arg) =
  [ IMov (Reg scratch_reg, idx_imm);
    ISar (Reg scratch_reg, Const 1L);
    IMov (Reg RAX, tuple_imm);
    ISub (Reg RAX, Const tuple_tag) ]

and compile_get_tuple (tuple : tag immexpr) (idx : tag immexpr) (env : arg name_envt tag_envt) tag =
  let tuple_imm = compile_imm tuple env tag in
  let idx_imm = compile_imm idx env tag in
  let validate_tuple_and_idx =
    validate_tuple_idx_bounds tuple_imm idx_imm err_GET_NOT_TUPLE err_GET_NOT_NUM
  in
  let setup_tuple_and_index = setup_tuple_and_index tuple_imm idx_imm in
  validate_tuple_and_idx @ setup_tuple_and_index
  @ [IMov (Reg RAX, RegOffsetReg (RAX, scratch_reg, word_size, word_size))]

and compile_set_tuple
    (tuple : tag immexpr)
    (idx : tag immexpr)
    (value : tag immexpr)
    (env : arg name_envt tag_envt)
    tag =
  let tuple_imm = compile_imm tuple env tag in
  let idx_imm = compile_imm idx env tag in
  let new_val_imm = compile_imm value env tag in
  let second_scratch_reg = Reg R13 in
  let validate_tuple_and_idx =
    validate_tuple_idx_bounds tuple_imm idx_imm err_SET_NOT_TUPLE err_SET_NOT_NUM
  in
  let setup_tuple_and_index = setup_tuple_and_index tuple_imm idx_imm in
  validate_tuple_and_idx @ setup_tuple_and_index
  @ [ IMov (second_scratch_reg, new_val_imm);
      IMov (RegOffsetReg (RAX, scratch_reg, word_size, word_size), second_scratch_reg);
      IMov (Reg RAX, new_val_imm) ]

and compile_match
    (e : tag immexpr)
    (branches : (string * string list * tag aexpr) list)
    (env : arg name_envt tag_envt)
    current_env
    (type_env : tag name_envt) : instruction list =
  let variant_tuple_location = compile_imm e env current_env in
  let lookup_env = try List.assoc current_env env with _ -> failwith "NEWERR" in
  let e_tag = get_metadata_I e in
  let done_label = sprintf "done_%d" e_tag in
  let variant_label name = sprintf "%s_%d" name e_tag in
  let load_variant_tuple_location_into_scratch =
    [IMov (Reg scratch_reg, variant_tuple_location); ISub (Reg scratch_reg, Const variant_tag)]
  in
  let compiled_branches =
    let move_binds_instructions binds =
      List.concat
        (List.mapi
           (fun idx bind ->
             load_variant_tuple_location_into_scratch
             @ [ IMov (Reg scratch_reg, RegOffset (idx + 2, scratch_reg));
                 IMov (find lookup_env bind, Reg scratch_reg) ] )
           binds )
    in
    let help (name, binds, body) =
      let load_binds = move_binds_instructions binds in
      let body_instructions = compile_aexpr body env current_env type_env in
      [ILabel (variant_label name)]
      @ load_variant_tuple_location_into_scratch @ load_binds @ body_instructions
      @ [IJmp (Label done_label)]
    in
    List.concat (List.map help branches)
  in
  let branch_apart_instructions =
    let help (name, _, _) =
      let load_variant_tag_into_scratch_reg =
        load_variant_tuple_location_into_scratch
        @ [IMov (Reg scratch_reg, RegOffset (0, scratch_reg))]
      in
      load_variant_tag_into_scratch_reg
      @ [ ICmp
            ( Reg scratch_reg,
              qword_const (try List.assoc name type_env with _ -> failwith ("THREE: " ^ name)) );
          IJe (Label (variant_label name)) ]
    in
    List.concat (List.map help branches)
  in
  branch_apart_instructions @ compiled_branches @ [ILabel done_label]

and compile_cexpr
    (e : tag cexpr)
    (env : arg name_envt tag_envt)
    current_env
    (type_env : tag name_envt) =
  match e with
  | CIf (cond, thn, els, tag) -> compile_if cond thn els tag env current_env type_env
  | CPrim1 (op, expr, tag) -> compile_prim1 op expr tag env current_env
  | CPrim2 (op, expr1, expr2, tag) -> compile_prim2 op expr1 expr2 tag env current_env
  | CShortCircuit (op, l, r, tag) -> compile_shortcircuit op l r tag env current_env type_env
  | CApp (func, args, call_type, _) -> (
      let arg_imms = List.map (fun arg -> compile_imm arg env current_env) args in
      match (func, call_type) with
      | ImmId (name, _), Native -> compile_native_fun name arg_imms
      | func, Snake -> compile_snake_fun func arg_imms env current_env
      | _ -> raise (InternalCompilerError "Invalid function and call_type pair") )
  | CImmExpr immexpr -> [IMov (Reg RAX, compile_imm immexpr env current_env)]
  | CTuple (elements, _) -> compile_tuple elements env current_env
  | CGetItem (tup, idx, _) -> compile_get_tuple tup idx env current_env
  | CSetItem (tup, idx, new_val, _) -> compile_set_tuple tup idx new_val env current_env
  | CLambda _ -> compile_anonymous_fun e env current_env type_env
  | CVariant (name, vals, _) -> compile_variant name vals env current_env type_env
  | CMatch (e, branches, _) -> compile_match e branches env current_env type_env

and compile_imm e (env : arg name_envt tag_envt) tag =
  match e with
  | ImmNum (n, _) -> Const (Int64.shift_left n 1)
  | ImmBool (true, _) -> const_true
  | ImmBool (false, _) -> const_false
  | ImmId (x, _) -> (
    try find (List.assoc tag env) x
    with _ -> failwith (sprintf "ERR IMM NOT FOUND IN ENV: %d %s" tag (get_env_names env)) )
  | ImmNil _ -> const_nil
;;

let compile_error_section ((name, code) : string * int64) : instruction list =
  [ILabel name; IMov (Reg RDI, Const code); IMov (Reg RSI, Reg RAX); ICall (Label err_function)]
;;

let compile_prog ((anfed : tag aprogram), (env : arg name_envt tag_envt)) : string =
  print_endline "MADE IT TO COMPILE";
  match anfed with
  | AProgram (types, body, tag) ->
      (* ADD TYPES HERE *)
      let type_env = get_variant_env types in
      let built_in_names = "?error" :: built_in_helpers in
      let built_in_strings = List.map (fun s -> "extern " ^ s) built_in_names in
      let header_functions = List.fold_left (fun s i -> sprintf "%s\n%s" s i) "" built_in_strings in
      let header = sprintf "section .text%s\nglobal ?our_code_starts_here" header_functions in
      let function_label, comp_body =
        compile_fun_body "?our_code_starts_here" [] body env tag type_env
      in
      let heap_start =
        [ ILineComment "heap start";
          IInstrComment
            ( IMov (Reg heap_reg, Reg (List.nth first_six_args_registers 0)),
              "Load heap_reg with our argument, the heap pointer" );
          IInstrComment (IAdd (Reg heap_reg, Const 15L), "Align it to the nearest multiple of 16");
          IInstrComment
            (IAnd (Reg heap_reg, HexConst 0xFFFFFFFFFFFFFFF0L), "by adding no more than 15 to it")
        ]
      in
      let set_stack_bottom =
        [IMov (Reg R12, Reg RDI)]
        @ compile_native_fun "?set_stack_bottom" [Reg RBP]
        @ [IMov (Reg RDI, Reg R12)]
      in
      let error_blocks = List.concat (List.map compile_error_section error_table) in
      let ocsh =
        to_asm (function_label @ set_stack_bottom @ heap_start @ comp_body @ error_blocks)
      in
      header ^ ocsh
;;

let add_built_ins (prog : sourcespan program) : sourcespan program =
  let (Program (types, decls, body, source)) = prog in
  let equal_decl =
    DFun
      ( "equal",
        [BName ("first", generic_type, source); BName ("second", generic_type, source)],
        EApp
          ( EId ("?equal", source),
            [EId ("first", source); EId ("second", source)],
            [generic_type],
            Native,
            source ),
        TyBool,
        source )
  in
  let print_decl =
    DFun
      ( "print",
        [BName ("first", generic_type, source)],
        EApp (EId ("?print", source), [EId ("first", source)], [generic_type], Native, source),
        generic_type,
        source )
  in
  (* let print_stack_decl =
    DFun
      ( "printStack",
        [BName ("first", false, source)],
        EApp
          ( EId ("printStack#", source),
            [EId ("first", source); EId ("second", source)],
            Native,
            source ),
        source )
  in *)
  (* let input_decl =
    DFun ("input", [], EApp (EId ("?input", source), [], [], Native, source), TyAny, source)
  in
    Program ([[equal_decl; print_decl; input_decl]] @ decls, body, source)
 *)
  Program (types, [[equal_decl; print_decl]] @ decls, body, source)
;;

let pick_alloc_strategy (strat : alloc_strategy) =
  match strat with
  | Naive -> naive_stack_allocation
  | Register -> register_allocation
;;

let run_if should_run f =
  if should_run then
    f
  else
    no_op_phase
;;

let compile_to_string
    ?(no_builtins = false)
    (alloc_strat : alloc_strategy)
    (prog : sourcespan program pipeline) : string pipeline =
  prog
  |> run_if (not no_builtins) (add_phase add_natives add_built_ins)
  |> add_err_phase well_formed Well_formed.is_well_formed
  |> add_err_phase type_checked Type_check.type_check
  |> add_phase desugared Desugar.desugar
  |> add_phase tagged tag
  |> add_phase renamed Rename.rename
  |> add_phase anfed (fun p -> atag (Anf.anf p))
  |> add_phase locate_bindings (pick_alloc_strategy alloc_strat)
  |> add_phase result compile_prog
;;

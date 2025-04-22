type 'a name_envt = (string * 'a) list

type typ =
  | TyBlank (* the programmer didn't write down a type at all. For later use *)
  | TyNil
  | TyInt
  | TyBool
  | TyAny
  | TyVar of string (* type variables like tau_1 *)
  | TyName of string
  | TyTup of typ list (* All the types of elements in a tuple *)
  | TyArr of typ list * typ (* Arrow types, containing argument types and return type *)
  | TyApp of typ * typ list (* Type applications, like `int list`, if we add them *)
  | TyUnion of string * (string * typ) list

type 'a typedef = UnionGroup of (string * (string * typ * 'a) list * 'a) list

let rec get_parametric_args (typ : typ) : string list =
  match typ with
  | TyBlank -> []
  | TyNil -> []
  | TyInt -> []
  | TyBool -> []
  | TyAny -> []
  | TyVar name -> [name]
  | TyName _ -> []
  | TyTup types -> List.flatten (List.map get_parametric_args types)
  | TyArr (args, out) -> List.flatten (List.map get_parametric_args (args @ [out]))
  | TyApp _ -> failwith "NOT YET IMPLEMENTED"
  | TyUnion _ -> failwith "NOT YET IMPLEMENTED"
;;

let rec same_type (typ1 : typ) (typ2 : typ) : bool =
  match (typ1, typ2) with
  | TyAny, _ -> true
  | _, TyAny -> true
  | TyBlank, TyBlank -> true
  | TyNil, TyNil -> true
  | TyInt, TyInt -> true
  | TyBool, TyBool -> true
  | TyVar name1, TyVar name2 -> name1 = name2
  | TyName name1, TyName name2 -> name1 = name2
  | TyTup types1, TyTup types2 ->
      if List.length types1 = List.length types2 then
        List.for_all2 same_type types1 types2
      else
        false
  | TyArr (args1, out1), TyArr (args2, out2) ->
      if List.length args1 = List.length args2 then
        List.for_all2 same_type args1 args2 && same_type out1 out2
      else
        false
  | TyUnion (name1, variants1), TyUnion (name2, variants2) ->
      let names1, types1 = List.split variants1 in
      let names2, types2 = List.split variants2 in
      if List.length types1 = List.length types2 then
        name1 = name2 && names1 = names2 && List.for_all2 same_type types1 types2
      else
        false
  | TyApp _, TyApp _ -> failwith "NOT YET IMPLEMENTED"
  | _, _ -> false
;;

let get_variant_env (typedefs : 'a typedef list) : int name_envt =
  let get_type_env (_, variants, _) = List.mapi (fun idx (name, _, _) -> (name, idx)) variants in
  let get_typedef_env typedef =
    match typedef with
    | UnionGroup types -> List.flatten (List.map get_type_env types)
  in
  List.flatten (List.map get_typedef_env typedefs)
;;

let get_union_types (typedefs : 'a typedef list) : typ name_envt =
  let get_type_env (name, variants, _) =
    (name, TyUnion (name, List.map (fun (name, typ, _) -> (name, typ)) variants))
    :: List.map (fun (variant_name, _, _) -> (variant_name, TyName name)) variants
  in
  let get_typedef_env typedef =
    match typedef with
    | UnionGroup types -> List.flatten (List.map get_type_env types)
  in
  List.flatten (List.map get_typedef_env typedefs)
;;

let get_variant_type (typedefs : 'a typedef list) : typ name_envt =
  let get_type_env (_, variants, _) = List.map (fun (name, typ, _) -> (name, typ)) variants in
  let get_typedef_env typedef =
    match typedef with
    | UnionGroup types -> List.flatten (List.map get_type_env types)
  in
  List.flatten (List.map get_typedef_env typedefs)
;;

type typ =
  | TyBlank (* the programmer didn't write down a type at all. For later use *)
  | TyNil
  | TyInt
  | TyBool
  | TyAny
  | TyVar of string (* type variables like tau_1 *)
  | TyTup of typ list (* All the types of elements in a tuple *)
  | TyArr of typ list * typ (* Arrow types, containing argument types and return type *)
  | TyApp of typ * typ list (* Type applications, like `int list`, if we add them *)

let rec get_parametric_args (typ : typ) : string list =
  match typ with
  | TyBlank -> []
  | TyNil -> []
  | TyInt -> []
  | TyBool -> []
  | TyAny -> []
  | TyVar name -> [name]
  | TyTup types -> List.flatten (List.map get_parametric_args types)
  | TyArr (args, out) -> List.flatten (List.map get_parametric_args (args @ [out]))
  | TyApp (base_type, applied_types) -> failwith "NOT YET IMPLEMENTED"
;;

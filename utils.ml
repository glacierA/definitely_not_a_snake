let rec find ls x =
  match ls with
  | [] -> raise (Errors.InternalCompilerError (Printf.sprintf "Name %s not found" x))
  | (y, v) :: rest ->
      if y = x then
        v
      else
        find rest x
;;

let rec replicate x i =
  if i = 0 then
    []
  else
    x :: replicate x (i - 1)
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

let remove_dups (list : 'a list) =
  let rec remove_dups_acc typ_args acc =
    match typ_args with
    | [] -> acc
    | first :: rest ->
        if List.mem first acc then
          remove_dups_acc rest acc
        else
          remove_dups_acc rest (acc @ [first])
  in
  remove_dups_acc list []
;;

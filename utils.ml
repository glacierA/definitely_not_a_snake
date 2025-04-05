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

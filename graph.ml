open Printf
module NeighborSet = Set.Make (String)

type neighborst = NeighborSet.t

module Graph = Map.Make (String)

type grapht = neighborst Graph.t

module StringSet = Set.Make (String)

type livet = StringSet.t

let empty : grapht = Graph.empty

let add_node (g : grapht) (name : string) : grapht =
  if Graph.mem name g then
    g
  else
    Graph.add name NeighborSet.empty g
;;

let add_directed_edge (g : grapht) (n1 : string) (n2 : string) : grapht =
  let g' = add_node (add_node g n1) n2 in
  let curr_neighbors = Graph.find n1 g' in
  Graph.add n1 (NeighborSet.add n2 curr_neighbors) g'
;;

let add_edge (g : grapht) (n1 : string) (n2 : string) : grapht =
  let g' = add_directed_edge g n1 n2 in
  add_directed_edge g' n2 n1
;;

let remove_vertex (g : grapht) (name : string) : grapht =
  let remove_from_neighbor name neighbor g =
    if Graph.mem neighbor g then
      let neighbor_set = Graph.find neighbor g in
      let new_neighbor_set = StringSet.remove name neighbor_set in
      Graph.add neighbor new_neighbor_set (Graph.remove neighbor g)
    else
      g
  in
  if Graph.mem name g then
    let edges = Graph.find name g in
    let graph_without_vertex = Graph.remove name g in
    let remove_in_neighbor = remove_from_neighbor name in
    StringSet.fold remove_in_neighbor edges graph_without_vertex
  else
    g
;;

let get_neighbors (g : grapht) (name : string) : string list =
  if Graph.mem name g then
    NeighborSet.fold (fun n ns -> n :: ns) (Graph.find name g) []
  else
    []
;;

let get_vertices (g : grapht) : string list =
  let keys, _ = List.split (Graph.bindings g) in
  keys
;;

let string_of_graph (g : grapht) : string =
  let string_of_neighbors (n : string) : string = ExtString.String.join ", " (get_neighbors g n) in
  ExtString.String.join "\n"
    (List.map (fun k -> sprintf "%s: %s" k (string_of_neighbors k)) (get_vertices g))
;;

let add_edges_one_to_many g v1 loV = List.fold_left (fun g v2 -> add_edge g v1 v2) g loV

let add_nodes g (nodes : string list) = List.fold_left add_node g nodes

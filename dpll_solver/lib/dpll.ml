open List

(* ----------------------------------------------------------- *)
(* Fonctions de base *)
(* ----------------------------------------------------------- *)

let filter_map filter list =
  let rec aux list ret =
    match list with
    | []   -> List.rev ret
    | h::t -> match (filter h) with
      | None   -> aux t ret
      | Some e -> aux t (e::ret)
  in aux list []

type literal        = int
type clause         = literal list
type cnf            = clause list
type interpretation = int list
type resultat       = Sat of interpretation | Unsat 

let cnf_of_int_list_list (l: int list list) : cnf = l

(* ----------------------------------------------------------- *)
(* Affichage du modèle *)
(* ----------------------------------------------------------- *)

let print_modele : resultat -> unit = function
  | Unsat   -> print_string "UNSAT\n"
  | Sat modele ->
      print_string "SAT\n";
      let modele_trie = List.sort (fun i j -> abs i - abs j) modele in
      List.iter (fun i -> Printf.printf "%d " i) modele_trie;
      print_string "0\n"

(* ----------------------------------------------------------- *)
(* Simplification *)
(* ----------------------------------------------------------- *)

let simplifie l clauses =
  filter_map
    (fun list ->
       if List.mem l list then None
       else Some (List.filter (fun x -> x <> -l) list))
    clauses

let%test "simplifie 1" =
  simplifie 1 [[1; -2]; [-1; 3]; [-3; 2]] = [[3]; [-3; 2]]

let%test "simplifie 2" =
  simplifie 5 [[1; 2]; [3]] = [[1; 2]; [3]]

let%test "simplifie 3" =
  simplifie 1 [] = []

let%test "simplifie 4" =
  simplifie (-2) [[1; -2; 2]; [3; -2]] = []

(* ----------------------------------------------------------- *)
(* Solveur split (référence) *)
(* ----------------------------------------------------------- *)

let rec solveur_split_rec clauses interpretation =
  if clauses = [] then Sat interpretation
  else if mem [] clauses then Unsat
  else
    let l = hd (hd clauses) in
    let branche = solveur_split_rec (simplifie l clauses) (l :: interpretation) in
    match branche with
    | Unsat -> solveur_split_rec (simplifie (-l) clauses) ((-l) :: interpretation)
    | _ -> branche

let solveur_split clauses = solveur_split_rec clauses []

(* ----------------------------------------------------------- *)
(* Fonctions DPLL *)
(* ----------------------------------------------------------- *)

let pur clauses =
  let list = List.flatten clauses in
  let rec aux l =
    match l with 
    | [] -> None 
    | a :: res ->
        if List.mem (-a) list then aux res
        else Some a
  in aux list

let%test "pur 1" = pur [[1; 2]; [2; 3]] = Some 1
let%test "pur 2" = pur [[-2; 1]; [-2; 3]] = Some (-2)
let%test "pur 3" = pur [[1; -1]; [2; -2]] = None

let unitaire clauses =
  let rec find_unitaire_clause = function
    | [] -> None
    | clause :: rest ->
        if List.length clause = 1 then Some (List.hd clause)
        else find_unitaire_clause rest
  in find_unitaire_clause clauses

let%test "unitaire 1" = unitaire [[1; 2]; [3]; [4; 5; 6]] = Some 3
let%test "unitaire 2" = unitaire [[1; 2]; [3; 4]; [5; 6]] = None
let%test "unitaire 3" = unitaire [] = None
let%test "unitaire 4" = unitaire [[]] = None
let%test "unitaire 5" = unitaire [[1; 2]; [5]; [3]; [4; 5]] = Some 5

(* ----------------------------------------------------------- *)
(* Propagation et solveur DPLL *)
(* ----------------------------------------------------------- *)

let rec propagate clauses interpretation =
  match unitaire clauses with
  | Some l -> propagate (simplifie l clauses) (l :: interpretation)
  | None ->
      (match pur clauses with
       | Some p -> propagate (simplifie p clauses) (p :: interpretation)
       | None -> (clauses, interpretation))

let rec solveur_dpll_rec clauses interpretation =
  let clauses, interpretation = propagate clauses interpretation in
  if clauses = [] then Sat interpretation
  else if mem [] clauses then Unsat
  else
    let l = hd (hd clauses) in
    match solveur_dpll_rec (simplifie l clauses) (l :: interpretation) with
    | Unsat -> solveur_dpll_rec (simplifie (-l) clauses) ((-l) :: interpretation)
    | res -> res

let solveur_dpll clauses =
  let resultat = solveur_dpll_rec clauses [] in
  print_modele resultat;
  resultat

(* ----------------------------------------------------------- *)
(* Tests DPLL *)
(* ----------------------------------------------------------- *)

let%test "DPLL SAT exemple_7_2" =
  match solveur_dpll (cnf_of_int_list_list [[1; -1; -3]; [-2; 3]; [-2]]) with
  | Sat _ -> true
  | Unsat -> false

let%test "DPLL SAT variante" =
  match solveur_dpll (cnf_of_int_list_list [[1; -1; -3]; [-2; -3]; [2]]) with
  | Sat _ -> true
  | Unsat -> false

let%test "DPLL UNSAT systeme" =
  match solveur_dpll (cnf_of_int_list_list [[-1; 2]; [1; -2]; [1; -3]; [1; 2; 3]; [-1; -2]]) with
  | Unsat -> true
  | Sat _ -> false

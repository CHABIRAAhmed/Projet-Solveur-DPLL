open List

(* Solveur DPLL récursif et fonctions auxiliaires. *)

(* Fonctions utilitaires. *)

(* filter_map : ('a -> 'b option) -> 'a list -> 'b list.
   Construit une nouvelle liste en gardant uniquement les Some. *)
let filter_map filter list =
  let rec aux list ret =
    match list with
    | []   -> List.rev ret
    | h::t -> match (filter h) with
      | None   -> aux t ret
      | Some e -> aux t (e::ret)
  in aux list [];;

let%test "filter_map" =
  (filter_map (fun x -> if x mod 2 = 0 then Some (x * 2) else None) [1; 2; 3; 4]) = [8; 4]


(* Représentations simples pour CNF/DPLL. *)
type literal        = int
type clause         = literal list
type cnf            = clause list
type interpretation = int list
type resultat       = Sat of interpretation | Unsat

(* Conversion directe: int list list -> cnf. *)
let cnf_of_int_list_list (l: int list list) : cnf = l

(* Affiche SAT/UNSAT puis un modèle trié par variable. *)
let print_modele: resultat -> unit = function
  | Unsat   -> print_string "UNSAT\n"
  | Sat modele -> print_string "SAT\n";
     let modele_trie = sort (fun i j -> (abs i) - (abs j)) modele in
     List.iter (fun i -> print_int i; print_string " ") modele_trie;
     print_string "0\n"

(* simplifie l clauses:
   - supprime toute clause contenant l
   - retire -l des autres
   Complexité: O(T) avec T = total d'occurrences. *)
let simplifie l clauses =
  filter_map (fun list ->
    if List.mem l list then None
    else Some (List.filter (fun x -> x <> -l) list)
  ) clauses;;

let%test "simplifie 1" = simplifie 1 [[1; -2]; [-1; 3]; [-3; 2]] = [[3]; [-3; 2]]
let%test "simplifie -2" = simplifie (-2) [[1; -2; 2]; [3; -2]] = [[1; 2]; [3]]
let%test "simplifie l absent" = simplifie 5 [[1;2]; [3]] = [[1;2]; [3]]
let%test "simplifie vide" = simplifie 1 [] = []

(* solveur_split_rec: solveur naïf par branchement (référence). *)
let rec solveur_split_rec clauses interpretation =
  (* l'ensemble vide de clauses est satisfiable *)
  if clauses = [] then Sat interpretation else
  (* la clause vide n'est jamais satisfiable *)
  if mem [] clauses then Unsat else
  (* branchement *) 
  let l = hd (hd clauses) in
  let branche = solveur_split_rec (simplifie l clauses) (l::interpretation) in
  match branche with
  | Unsat -> solveur_split_rec (simplifie (-l) clauses) ((-l)::interpretation)
  | _    -> branche

let solveur_split clauses = solveur_split_rec clauses []

(* Solveur DPLL récursif *)

(* pur: retourne un littéral dont la négation n'apparaît pas.
   Implémentation: table de hachage des littéraux pour tester -l en O(1) amorti.
   Complexité: O(T) temps/mémoire. *)
let pur clauses =
  (* Un littéral est pur si sa négation n'apparaît pas dans la formule. *)
  let lits = List.flatten clauses in
  let tbl = Hashtbl.create 97 in
  List.iter (fun l -> Hashtbl.replace tbl l true) lits;
  let rec find = function
    | [] -> None
    | l :: tl -> if Hashtbl.mem tbl (-l) then find tl else Some l
  in
  find lits

(* unitaire: détecte une clause [l] et retourne l. O(#clauses). *)
let unitaire clauses =
  (* Fonction auxiliaire pour vérifier si une clause est unitaire *)
  let rec find_unitaire_clause = function
    | [] -> None
    | clause :: rest ->
        (* Une clause unitaire contient exactement un littéral *)
        if List.length clause = 1 then
          Some (List.hd clause)
        else
          find_unitaire_clause rest
  in
  find_unitaire_clause clauses

(* solveur_dpll_rec: DPLL avec propagation (unitaires, purs) puis split.
   - Propagation jusqu'au point fixe
   - Arrêts SAT/UNSAT
   - Branchement sur un littéral
   Complétude garantie; exponentiel au pire, réduit par la propagation. *)
let rec solveur_dpll_rec clauses interpretation =
  (* cas terminaux *)
  if clauses = [] then Sat interpretation else
  if mem [] clauses then Unsat else
  (* propagation jusqu'au point fixe *)
  let rec propagate cls interp =
    match unitaire cls with
    | Some l -> propagate (simplifie l cls) (l :: interp)
    | None -> (
        match pur cls with
        | Some l -> propagate (simplifie l cls) (l :: interp)
        | None -> (cls, interp)
      )
  in
  let cls', interp' = propagate clauses interpretation in
  if cls' = [] then Sat interp' else
  if mem [] cls' then Unsat else
  let l = hd (hd cls') in
  match solveur_dpll_rec (simplifie l cls') (l :: interp') with
  | Unsat -> solveur_dpll_rec (simplifie (-l) cls') ((-l) :: interp')
  | sat -> sat

let solveur_dpll clauses = solveur_dpll_rec clauses []

let%test "unitaire - clause unitaire présente" =
  unitaire [[1; 2]; [3]; [4; 5; 6]] = Some 3

let%test "unitaire - aucune clause unitaire" =
  unitaire [[1; 2]; [3; 4]; [5; 6]] = None

let%test "unitaire - liste vide" =
  unitaire [] = None

let%test "unitaire - clause vide" =
  unitaire [[]] = None

let%test "unitaire - plusieurs clauses unitaires" =
  unitaire [[1; 2]; [5]; [3]; [4; 5]] = Some 5

(* Tests pour pur *)
let%test "pur - positif" = (match pur [[1;2]; [2;3]] with Some l -> l = 1 || l = 3 | None -> false)
let%test "pur - négatif" = (match pur [[-2;1]; [-2;3]] with Some l -> l = -2 | None -> false)
let%test "pur - aucun" = (pur [[1;-1]; [2;-2]]) = None

(* Tests pour solveur_dpll_rec *)
let%test "dpll SAT exemple_7_2" =
  let cnf = [[1;-1;-3];[-2;3];[-2]] in
  match solveur_dpll (cnf_of_int_list_list cnf) with Sat _ -> true | _ -> false

let%test "dpll UNSAT systeme" =
  let cnf = [[-1;2];[1;-2];[1;-3];[1;2;3];[-1;-2]] in
  match solveur_dpll (cnf_of_int_list_list cnf) with Unsat -> true | _ -> false

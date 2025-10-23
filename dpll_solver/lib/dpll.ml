open List

(** Ce fichier contient les fonctions à compléter. *)

(** Fonctions utilitaires. *)

(** filter_map : ('a -> 'b option) -> 'a list -> 'b list
   disponible depuis la version 4.08.0 de OCaml dans le module List :
   pour chaque élément de `list', appliquer `filter' :
   - si le résultat est `Some e', ajouter `e' au résultat ;
   - si le résultat est `None', ne rien y ajouter.
   Attention, cette implémentation inverse l'ordre de la liste *)
let filter_map filter list =
  let rec aux list ret =
    match list with
    | []   -> List.rev ret
    | h::t -> match (filter h) with
      | None   -> aux t ret
      | Some e -> aux t (e::ret)
  in aux list []

(* Ceci est un exemple de test unitaire pour la fonction filter_map. *)
let%test "filter_map" = (filter_map (fun x -> if x mod 2 = 0 then Some (x * 2) else None) [1; 2; 3; 4]) = [8; 4]


(** Voici une proposition de types pour une implémentation simple.
    Vous pouvez éventuellement changer les types dans un deuxième temps. *)
type literal        = int
type clause         = literal list
type cnf            = clause list
type interpretation = int list
type resultat       = Sat of interpretation | Unsat 

(** Avec ce choix de type cette fonction est l'identité. *)
let cnf_of_int_list_list (l: int list list) : cnf = l

(** print_modele : resultat -> unit afficher le résultat *)
let print_modele : resultat -> unit = function
  | Unsat   -> print_string "UNSAT\n"
  | Sat modele ->
      print_string "SAT\n";
      let modele_trie = List.sort (fun i j -> abs i - abs j) modele in
      List.iter (fun i -> Printf.printf "%d " i) modele_trie;
      print_string "0\n"

(* -------------------------------------------------------------------------------------------------------------------- *)
(* -----------------------------------------------------Simplifier----------------------------------------------------- *)
(* -------------------------------------------------------------------------------------------------------------------- *)

(** simplifie : int -> int list list -> int list list
  Simplifie une formule CNF (liste de clauses) en fonction d’un littéral choisi.

  La fonction applique la règle de simplification du DPLL :
  1. Si une clause contient le littéral l, elle est satisfaite → on la supprime.
  2. Sinon, on retire le littéral opposé -l de la clause (car il est faux).
  3. On renvoie la nouvelle liste de clauses simplifiée.*)

let simplifie l clauses = 
  filter_map
    (fun list ->
       (* Si la clause contient l, elle est vraie donc on la retire du résultat *)
       if List.mem l list then None
       else 
         (* Sinon, on garde la clause mais on enlève le littéral opposé -l *)
         Some (List.filter (fun x -> x <> -l) list))
    clauses

(* ---------------------------------------------------------------------------- *)
(* -----------------------------Tester-Simplifier------------------------------ *)
(* ---------------------------------------------------------------------------- *)

let%test "simplifie 1" =
  simplifie 1 [[1; -2]; [-1; 3]; [-3; 2]] = [[3]; [-3; 2]]

let%test "simplifie 2" =
  simplifie 5 [[1; 2]; [3]] = [[1; 2]; [3]]

let%test "simplifie 3" =
  simplifie 1 [] = []

let%test "simplifie 4" =
  simplifie (-2) [[1; -2; 2]; [3; -2]] = []


(** solveur_split_rec : cnf -> interpretation -> resultat
   exemple d'utilisation de `simplifie' cette fonction ne doit pas être modifiée, sauf si vous changez 
   le type de la fonction simplifie *)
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


(** Solveur dpll récursif *)

(* -------------------------------------------------------------------------------------------------------------------- *)
(* --------------------------------------------------------pur--------------------------------------------------------- *)
(* -------------------------------------------------------------------------------------------------------------------- *)

(** pur : int list list -> int option
  Recherche un littéral pur dans une formule CNF.

  - Un littéral est dit *pur* si son opposé n'existe pas dans la formule
    (par exemple, on trouve 3 mais jamais -3 dans toute la formule).

  La fonction renvoie :
  - Some a si un littéral pur a est trouvé ;
  - None si aucun littéral pur n’existe.
*)
let pur clauses =
  (* On aplatit la liste de clauses pour obtenir la liste de tous les littéraux *)
  let list = List.flatten clauses in

  (* Fonction auxiliaire récursive parcourant les littéraux un à un *)
  let rec aux l =
    match l with 
    | [] -> None   (* Plus de littéraux : aucun littéral pur trouvé *)
    | a :: res ->
        (* Si le littéral opposé -a est présent quelque part,
           alors a n’est pas pur donc on continue avec le reste *)
        if List.mem (-a) list then aux res
        else 
          (* Sinon, a est pur et on le renvoie *)
          Some a
  in
  aux list

(* ---------------------------------------------------------------------------- *)
(* ---------------------------------Tester-pur--------------------------------- *)
(* ---------------------------------------------------------------------------- *)

let%test "pur 1" = pur [[1; 2]; [2; 3]] = Some 1
let%test "pur 2" = pur [[-2; 1]; [-2; 3]] = Some (-2)
let%test "pur 3" = pur [[1; -1]; [2; -2]] = None


(* -------------------------------------------------------------------------------------------------------------------- *)
(* ----------------------------------------------------unitaire-------------------------------------------------------- *)
(* -------------------------------------------------------------------------------------------------------------------- *)

(** unitaire : int list list -> int option
  Recherche un littéral unitaire dans une formule CNF.

  - Une clause est dite *unitaire* si elle ne contient qu’un seul littéral.
    Exemple : [[3]; [1; -2]; [-1]] → les clauses [3] et [-1] sont unitaires.

  La fonction renvoie :
  - Some l si une clause unitaire contenant le littéral [l] est trouvée ;
  - None s’il n’y a pas de clause unitaire.
*)

let unitaire clauses =
  (* Fonction auxiliaire récursive qui parcourt les clauses une à une *)
  let rec find_unitaire_clause = function
    | [] -> None  (* Fin de la liste : aucune clause unitaire trouvée *)
    | clause :: rest ->
        (* Si la clause ne contient qu’un seul littéral, on le renvoie *)
        if List.length clause = 1 then Some (List.hd clause)
        else 
          (* Sinon, on continue la recherche dans les clauses suivantes *)
          find_unitaire_clause rest
  in
  find_unitaire_clause clauses

(* ---------------------------------------------------------------------------- *)
(* ----------------------------Tester-unitaire--------------------------------- *)
(* ---------------------------------------------------------------------------- *)

let%test "unitaire 1" = unitaire [[1; 2]; [3]; [4; 5; 6]] = Some 3
let%test "unitaire 2" = unitaire [[1; 2]; [3; 4]; [5; 6]] = None
let%test "unitaire 3" = unitaire [] = None
let%test "unitaire 4" = unitaire [[]] = None
let%test "unitaire 5" = unitaire [[1; 2]; [5]; [3]; [4; 5]] = Some 5


(* -------------------------------------------------------------------------------------------------------------------- *)
(* -------------------------------------------------Dpll_Solveur------------------------------------------------------- *)
(* -------------------------------------------------------------------------------------------------------------------- *)

(** simplifie_rec : int list list -> int list -> (int list list * int list)
  Simplifie récursivement la formule en appliquant :
   - la propagation unitaire
   - la règle du littéral pur
*)
let rec simplifie_rec clauses interpretation =
  match unitaire clauses with
  | Some l ->
      (* Clause unitaire trouvée donc on simplifie la formule et on ajoute le littéral *)
      simplifie_rec (simplifie l clauses) (l :: interpretation)
  | None ->
      match pur clauses with
      | Some p ->
          (* Littéral pur trouvé donc on simplifie la formule et on ajoute le littéral *)
          simplifie_rec (simplifie p clauses) (p :: interpretation)
      | None ->
          (* Plus de simplifications possibles on renvoie la formule et l’interprétation *)
          (clauses, interpretation)

(** solveur_dpll_rec : int list list -> int list -> resultat
  Cœur récursif de l’algorithme DPLL (Davis-Putnam-Logemann-Loveland).
  elle Renvoie :
  - Sat interpretation si la formule est satisfiable,
  - Unsat sinon.
*)

let rec solveur_dpll_rec clauses interpretation =
  (* Étape 1 : simplification récursive *)
  let clauses, interpretation = simplifie_rec clauses interpretation in

  (* Étape 2 : cas terminaux *)
  if clauses = [] then Sat interpretation         (* Toutes les clauses sont satisfaites *)
  else if mem [] clauses then Unsat              (* Une clause vide ⇒ contradiction *)
  else
    (* Étape 3 : choix d’un littéral de branchement (le premier de la première clause) *)
    let l = hd (hd clauses) in
    match solveur_dpll_rec (simplifie l clauses) (l :: interpretation) with
    | Unsat ->
        (* Si la branche avec l mène à un échec,
           on essaie la branche opposée avec -l. *)
        solveur_dpll_rec (simplifie (-l) clauses) ((-l) :: interpretation)
    | res -> res   (* Sinon, on renvoie le résultat trouvé *)


(** solveur_dpll : int list list -> resultat
  Fonction principale du solveur DPLL.

  - Lance la recherche récursive à partir d’une interprétation vide.
  - Affiche le modèle trouvé (si satisfaisable).
  - Retourne le résultat (Sat ou Unsat).
*)

let solveur_dpll clauses = solveur_dpll_rec clauses []

(* ---------------------------------------------------------------------------- *)
(* ------------------------------Tester-Dpll----------------------------------- *)
(* ---------------------------------------------------------------------------- *)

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

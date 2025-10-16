
(** Littéraux: entiers. n = variable vraie, -n = variable fausse. *)
type literal 
(** Clause: disjonction de littéraux (liste). *)
type clause
(** CNF: conjonction de clauses (liste de listes). *)
type cnf 
type interpretation 
type resultat = Sat of interpretation | Unsat

(** Conversion: liste de listes d'entiers -> cnf. *)
val cnf_of_int_list_list : int list list -> cnf

(** Affiche SAT/UNSAT et, pour SAT, un modèle. *)
val print_modele : resultat-> unit

(** Solveur naïf par branchement (référence). *)
val solveur_split : cnf -> resultat

(** Solveur DPLL avec propagation et split. *)
val solveur_dpll : cnf -> resultat

(** Détection d'une clause unitaire (taille 1). *)
val unitaire : cnf -> literal option
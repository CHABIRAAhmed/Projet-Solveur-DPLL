open Dpll_solver.Dpll

(* Fonction de test pour la fonction unitaire *)
let test_unitaire () =
  print_string "=== Tests de la fonction unitaire ===\n";
  
  (* Test 1: clause unitaire présente *)
  let result1 = unitaire [[1; 2]; [3]; [4; 5; 6]] in
  print_string "Test 1 - clause unitaire présente: ";
  (match result1 with
   | Some l -> print_string ("Some " ^ string_of_int l ^ " ✓\n")
   | None -> print_string "None ✗\n");
  
  (* Test 2: aucune clause unitaire *)
  let result2 = unitaire [[1; 2]; [3; 4]; [5; 6]] in
  print_string "Test 2 - aucune clause unitaire: ";
  (match result2 with
   | Some l -> print_string ("Some " ^ string_of_int l ^ " ✗\n")
   | None -> print_string "None ✓\n");
  
  (* Test 3: liste vide *)
  let result3 = unitaire [] in
  print_string "Test 3 - liste vide: ";
  (match result3 with
   | Some l -> print_string ("Some " ^ string_of_int l ^ " ✗\n")
   | None -> print_string "None ✓\n");
  
  (* Test 4: clause vide *)
  let result4 = unitaire [[]] in
  print_string "Test 4 - clause vide: ";
  (match result4 with
   | Some l -> print_string ("Some " ^ string_of_int l ^ " ✗\n")
   | None -> print_string "None ✓\n");
  
  (* Test 5: plusieurs clauses unitaires *)
  let result5 = unitaire [[1; 2]; [5]; [3]; [4; 5]] in
  print_string "Test 5 - plusieurs clauses unitaires: ";
  (match result5 with
   | Some l -> print_string ("Some " ^ string_of_int l ^ " ✓\n")
   | None -> print_string "None ✗\n");
  
  (* Test 6: clause unitaire avec littéral négatif *)
  let result6 = unitaire [[1; 2]; [-3]; [4; 5]] in
  print_string "Test 6 - clause unitaire négative: ";
  (match result6 with
   | Some l -> print_string ("Some " ^ string_of_int l ^ " ✓\n")
   | None -> print_string "None ✗\n");
  
  print_string "=== Fin des tests ===\n"

let () = test_unitaire ()

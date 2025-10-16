# Makefile simple pour DPLL (équiv Dune)
dpll:
	cd dpll_solver && dune build

test:
	cd dpll_solver && dune test

run:
	cd dpll_solver && dune exec dpll_solver ../$(FILE)

.PHONY: dpll test run clean
clean:
	cd dpll_solver && dune clean
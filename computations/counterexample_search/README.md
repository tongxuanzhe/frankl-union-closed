# Counterexample searches for Frankl's conjecture (all negative so far)

| File | Search | Outcome |
|---|---|---|
| `anneal_frankl.cpp` | Simulated annealing over union-closed families on 13–15 points (generators, union closure). Score (2·max frequency − \|F\|)/\|F\|; a counterexample needs score < 0. | Never below 0. Random families stay far from it (≥ ~0.25). The optimum 0 is reached only by trivial or Boolean-type families. |
| `horn.cpp` | Dual form: annealing over Horn implications P → x on 13–16 points; closed sets form an intersection-closed family; a counterexample needs every point in more than half the closed sets. | Never above 0. The searches converge to Boolean-type equality cases. |
| `frankl_lp.py`, `lp_climb.py` | Necessary-condition search on the closure space of Max J (notes §8): is "every maximal join-irreducible has \|↑m\| > n/2" consistent with f(C) ≥ 1, f([k]) = 1 and the injection inequalities of Lemma 2.13? Random sampling and hill climbing for k = 6…9. | Random search finds only LP value ≤ 0. But the uniform matroid spaces U₅,₇, U₆,₈, U₆,₉ and U₇,₉ give a **positive** LP. The proved inequalities alone do not exclude a counterexample there; see notes §8. |

Build: `g++ -O3 -std=c++17 horn.cpp -o horn; ./horn 14 SEED 4000`, and the same for `anneal_frankl.cpp` (`./af N SEED ITERS CAP`).

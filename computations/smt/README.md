# Presburger (SMT) proofs for notes §13.19–13.20

All scripts need `pip install z3-solver` (and `cvc5` for `run_cvc5.py`). Each encodes a statement about
run-structured sets on ℤ_k with k = 2h + 1 symbolic, i.e. for all odd k at once, and asks the solver for a
counterexample; `unsat` proves the statement.

| script | statement | result |
|---|---|---|
| `halfstep_z3.py [test\|all]` | two-run W, y ∈ W: the half-step class H (2·(h+1) ≡ 1) has no option when hard | z3 unsat (0.2 s); cvc5 unsat (0.8 s) |
| `tworun_z3.py [k]` | two-run lemma: every y ∈ W has a class in {n, i+1, ℓ−i, H} that is hard with no option | z3 unsat (4.5 s); cvc5 unsat (55 s) |
| `tworun_z3_drop.py` (env DROP=j) | the same with candidate j removed | DROP=0 (n): unsat; DROP=1,2,3: sat, models confirmed by brute force |
| `threerun_z3.py`, `cegar3.py` | 3-run analogue for adjacent pairs (counterexample-guided) | first all-k model with no separating class: k = 363, a genuine compatible pair (refutes (F1)) |

`run_cvc5.py file.smt2` runs cvc5 on the SMT-LIB export of a formula (export: set env OUT in the `*_export` variant,
or call `s.to_smt2()`). Faithfulness of the encodings: at fixed k they agree with the brute-force programs
(`tworun_check.cpp`, `verify_pair.cpp`), and every `sat` model was confirmed by brute force.

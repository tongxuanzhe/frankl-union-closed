# Computations: exhaustive checks of MK3 (pair-sum Frankl) on small lattices

All results are exact integer computations. No floating point is involved in any
verdict. Mathematical background and statements are in
`../papers/MK3_PAIR_SUM_NOTES.md`.

## Programs

| File | What it does |
|---|---|
| `enum_lattices.cpp` | Generates every finite lattice with at most NMAX elements, up to isomorphism, by canonical augmentation (McKay). Each step adds one join-irreducible element (Prop. 2.7 of the notes). Isomorph rejection uses nauty. For every lattice it evaluates Frankl, MK3 and a triple-sum variant, and it can dump near-tight lattices. |
| `enum_families.cpp` | Enumerates every labelled union-closed family on [k] that contains ∅, for k ≤ 5. This covers every lattice with at most 5 join-irreducibles, in dual form. It evaluates Frankl, MK3 and MaxJ-MK3. |
| `crosscheck_bruteforce.py` | Independent brute force for n ≤ 9. It enumerates naturally labelled DAGs, tests the lattice axioms directly, and removes isomorphs by trying all permutations. It shares no code or method with the C++ enumerator. |
| `anneal_mk3.cpp` | Simulated-annealing search for MK3 counterexamples among union-closed families on 6–12 points. Heuristic only; it proves nothing. |
| `enum_variants.cpp` | `enum_lattices.cpp` plus diagnostics: MaxJ-MK3, the variants shown false (§6 of the notes), the complement criterion (Prop. 2.9) and the T-criterion (Cor. 2.11), tabulated by \|Max J\|. |
| `near_boolean.cpp` | Exhaustive local search. Generates, up to isomorphism, every lattice within D add/delete-a-join-irreducible moves of a seed (B₄, B₅, B₃×C₃, B₂×C₃), up to 64 elements, and checks MK3 and MaxJ-MK3. |
| `structured_lattices.py` | MK3 / MaxJ-MK3 on large structured lattices and their duals: weak orders, Tamari, partition, subgroup and face lattices, cyclic-window union-closed families (incl. the 30-element C₇ 3-window family), and the 11-element funnel. |
| `bad_closures.py` | Classifies the closure spaces on k ≤ 5 points that defeat the T-criterion. This is the computer-assisted step of Theorem 2.12. |
| `bad_closures.cpp` | The same classification with exact pruning, fast enough for k = 6 (first step of Theorem 2.14). Gives 2 spaces for k = 5 and 109,826 for k = 6, up to isomorphism. |
| `bad_closures_unpruned.cpp` | Cross-check of `bad_closures.cpp`: the same enumeration without the T-criterion pruning, restricted to pair graphs with at most E closed pairs. |
| `mk3_lp_certificates.py` | For each exceptional closure space, solves the LP of Theorem 2.14 (scipy/HiGHS). It then rationalizes the dual solution and **verifies it in exact rational arithmetic** as a certificate that some pair of maximal join-irreducibles has slack ≤ 0 (second step of Theorem 2.14). |

## Build

```
sudo apt-get install -y libnauty-dev          # nauty 2.8.8 was used
g++ -O2 -std=c++17 -DWORDSIZE=64 -DMAXN=WORDSIZE enum_lattices.cpp \
    -I/usr/include/x86_64-linux-gnu -lnautyL1 -o enum_lattices
g++ -O2 -std=c++17 -DWORDSIZE=64 -DMAXN=WORDSIZE enum_variants.cpp \
    -I/usr/include/x86_64-linux-gnu -lnautyL1 -o enum_variants
g++ -O2 -std=c++17 enum_families.cpp -o enum_families
g++ -O2 -std=c++17 anneal_mk3.cpp   -o anneal_mk3
g++ -O2 -std=c++17 bad_closures.cpp -o bad_closures
g++ -O2 -std=c++17 bad_closures_unpruned.cpp -o bad_closures_unpruned
pip install scipy numpy                       # for mk3_lp_certificates.py
```

## Run

```
./enum_lattices 14 near14.txt 0 0 1 -1 9     # n <= 14, single process, dump slack >= -1 for n >= 9
# parallel: split the search tree at size 11 into 4 parts
for k in 0 1 2 3; do ./enum_lattices 16 dump16_$k.txt 11 $k 4 -1 15 > out16_$k.txt & done
./enum_variants 13 var13.txt
./near_boolean B4 5        # all lattices within 5 moves of B4
python3 structured_lattices.py
python3 bad_closures.py 5
./bad_closures 6 > bad6.txt                   # ~15 min; 109,826 spaces
python3 mk3_lp_certificates.py 6 bad6.txt     # ~20 min; exact certificate for each
./enum_families 5
python3 crosscheck_bruteforce.py 9
```

Output columns of `enum_lattices`: `n`, number of lattices, Frankl failures,
MK3 failures, number with MK3 slack 0, maximum MK3 slack, triple-sum failures,
number with MK3 slack −1. When the tree is split, each part only counts sizes
≥ SPLIT_SIZE; add the parts together (see `results/`).

## Validation of the enumeration

* For every n ≤ 16, the number of isomorphism classes produced equals OEIS
  A006966: 1, 1, 1, 2, 5, 15, 53, 222, 1078, 5994, 37622, 262776, 2018305,
  16873364, 152233518, 1471613387. Sizes 11–15 were produced twice, by runs
  split at different sizes, with identical statistics.
* `crosscheck_bruteforce.py` reproduces, for n ≤ 9, the counts and also the
  MK3 statistics: number of tight lattices and maximum slack.
* `enum_families` reproduces the numbers of Moore families on k ≤ 5 points:
  2, 7, 61, 2480, 1385552.

## Results (details in `results/`)

| Check | Scope | Outcome |
|---|---|---|
| MK3 | all 171,432,957 lattices with \|L\| ≤ 15 | 0 failures (`lattices_*`) |
| MK3 | all 1,471,613,387 lattices with \|L\| = 16 | 0 failures. Slack 0 only for B₄; no lattice of size 16 has slack −1 (`lattices_n16_*`, `near_tight_n15_n16.txt`) |
| MK3, MaxJ-MK3 | all lattices with \|J\| ≤ 5 (1,385,552 labelled families on 5 points; lattices up to 32 elements) | 0 failures (`families_k_le_5.txt`) |
| MaxJ-MK3, complement criterion, T-criterion | all 2,326,075 lattices with \|L\| ≤ 13 | 0 failures (`variants_n_le_13.txt`) |
| MaxJ-MK3 for \|Max J\| = 6 (Theorem 2.14) | all 109,826 closure spaces on 6 points that defeat the T-criterion | exact LP certificate for every one; LP optimum ≤ −5 in all cases (`bad_closures_k6_summary.txt`, `lp_certificates_k6.txt`) |
| MK3, MaxJ-MK3 | 6.4 million lattices within 3–5 moves of B₄, B₅, B₃×C₃, B₂×C₃ (up to 36 elements) | 0 failures. The near-tight (slack −1) lattices found are 1 ⊕ B_k, B_k with a subdivided atom edge, and B₄ minus a coatom (`near_boolean.txt`) |
| MK3, MaxJ-MK3 | 31 structured lattices, each with its dual, up to 720 elements | 0 failures; all far from tight except B₄ (`structured_lattices.txt`) |
| complement criterion | Π₄, Π₅, PG(2,2) and its dual | **fails** (no admissible pair). The criterion is not a general route. |
| tropical scan (notes §13.6): fibre powers, top families, H1 | all 19,199,439 lattices with \|L\| ≤ 14 (`enum_tropical.cpp`) | no tropical counterexample; H1″ holds; H1′ false from n = 11; AF-max fails along L₁₃^{×t}, t ≥ 6 (`tropical_n_le_14.txt`) |
| H1 induction variants, V3m (notes §13.8) | all lattices with \|L\| ≤ 14; `h1_search.py` structured search (712,350 lattices, 3 ≤ \|J₀\| ≤ 7) | V3 and V3m: 0 failures; the for-all and atom variants fail from n = 11 (`tropical_n_le_14.txt`) |
| cores and the cycle (notes §13.9): core lemma, K2, W2, S | all lattices with \|L\| ≤ 14; `core_check.py` on 39,666 random lattices; `h1_search.py` antichain mode (769,350 designs) | core lemma: 0 violations on 17.1 M top members; K2, W2, Int, Ustab: 0 failures; antichain search: nothing found; S fails once at n = 14; pair bound, P1, Π and the S-witness rules are false (`tropical_n_le_14.txt`) |
| **H1 counterexample** (notes §13.11) | cyclic projective planes of order q = 2, 3, 4, 5, 7 as hub lattices (`singer_hub.cpp`; `gadget_lattices.py singer q --check` for q ≤ 5) | H1, H1″ and V3m **fail** from q = 5 (n = 7,721: top family {∅} ∪ all 31 singletons; q = 7: n = 125,003, top family = 57 singletons); (TF) and Frankl hold there |
| **(TF) violation search** (notes §13.12) | general hub model (`tf_hub.cpp`, 7–8 hubs), translation-invariant designs with private atoms (`circ_tf.cpp`, k ≤ 16) and with two atom orbits (`circ2_tf.cpp`, k = 7, 9), r → ∞ limit (`tropical_hub.cpp`); designs with an extreme hub skipped | ≈ 1.0 × 10⁸ designs, **no** Theorem 13.7 violation; symmetric designs with k ≤ 16 always have top family {∅} |
| **Large-block proposition** (notes Prop 13.23) | `block_tf_check.py`: fibre formula of the r-fold blow-up vs `hub_search.fibres` on the explicit blow-up (r = 1, 2), and the conclusion at r = 40 | 542,848 agreements; 271,424 designs, all with a hub in ≤ 1/2 of the top members |
| **Targeted translation-invariant constructions** (notes §13.13) | `targeted_T.cpp m n Ttype param secs seed [free]`: fixed big T (arc, box, random, Paley), closure-compatible rules only, hill-climb log₂N(T) − log₂N(∅); `paley_rules_scan.py`: the Q-equivariant rule (a+b)/2 + c·\|a−b\| | Paley/random T: K_T(d) = {0, d} (Boolean closure); arcs and boxes: optimum has no free point, deficit 5.0–7.9 bits; Paley rule closes T only as the Paley tournament |
| **AD inequality and transitive ceiling** (notes §13.14) | `ad_check.py secs seed`: Lemma 13.27 on all pairs of hub sets of random general designs; Cor. 13.28(a) on every hub set of random translation-invariant designs and Singer q = 2, 3; fibres computed by `hub_search.fibres` and by the r = 1 blow-up formula of `block_tf_check.py`, which must agree; exact integer tests | seed 4, 400 s: 196,835 + 196,835 designs, 20,184,978 pairs, no failure (top-member case vacuous at these sizes) |
| **Forcing lemma; search inside the window of core C** (notes §13.15) | `forcing_check.py secs seed`: Lemma 13.30 for every Z and every R ⊆ Z of random general designs (fibres two ways, exact); `circ_tf 17 600 11 2 big`, `circ_tf 18 600 12 2 big`: translation-invariant designs with dense rules, N_max down to k + 1 | 1,338,138 designs, 120,298,644 pairs, no failure; 605,575 + 284,547 designs, top family always {∅}, no (TF) violation |
| **Smallest window: k = 7, 9 with 21–42 atoms** (notes §13.16) | `window_tf.cpp k r secs seed [maxT [maxShare]]`: Z_k-invariant designs with r atom orbits, fibres by independent-set counts on free atoms, exact level-sum test; `window_tf dump …` cross-checked against `hub_search.fibres` (300 designs, 0 disagreements) | 163.5 million designs, no violation; objective flat (big sets stay ≥ 2^5.6 below the top), weak evidence |
| **Quantitative lemma in the translation-invariant class; Thm 13.36** (notes §13.17) | `pexact.cpp k` (LO=…): every T with \|T\| ≥ LO up to rotations and units, every single-target rule system closing T, brute force over subsets for N(T), N(∅), i(G[W]); `pcheck.cpp k` (odd k): rotations only, closure tested on all pairs of T, N(T) from free points + independent-set recursion; `tsweep.cpp k restarts steps seed` (env LO, HI, ALL, OBJQ1, COMPLETE): hill-climb per T; `q1_multi.cpp k r designs seed`: (Q) analogue in random multi-orbit designs | N(T) < N(∅) for every closed \|T\| ≥ k/2, k ≤ 19 (two programs agree); (P) tight only at k = 15, 17, 19 (complete rule graph, one free point); (Q) never fails for \|T\| ≥ k/2 (k ≤ 19) nor for any T with k ≤ 11; complete systems: ≤ 1 free point (exhaustive k ≤ 19, hill-climb to 23) |
| **(F1): at most one free point for complete systems** (notes §13.18) | `free_sep.cpp k` (env SHOW, PAIRS): every T with \|T\| > k/2 up to rotation; K_T(d), O(y, d) per class, freeable points, compatible pairs, separating classes; `free_check2.cpp k`: independent check by testing every c against every pair of T ∪ {y₁, y₂}; `free_near.cpp k` (prime k): failing-class count for all pairs y₁, y₂ ∈ W; `complete_free.cpp k`: DFS over complete systems closing T, non-basin sets and free points | no compatible pair of freeable points for any odd k ≤ 33 (both programs agree); prime k: never two freeable points; composite k: freeable pairs differ by a non-unit and are separated inside ⟨e⟩; prime k ≤ 19: every pair of points of W fails in ≥ 2 classes |
| **Two-run lemma; excess σ** (notes §13.19) | `tworun_check.cpp k`: every two-run W, first killing class among n, i+1, ℓ−i, H; `tworun_hard.cpp k`: how often each candidate is hard, and hard with an option; `sigma_dist.cpp k`: σ = b − (m − H) over all T and over T with a freeable point; `bcover.cpp k`: points whose hard classes all lie in B | every point of every two-run W has a killing class in the family, odd k ≤ 81; class H never hard-with-option (k = 11–61 tested); σ reaches H − 2 over all T but is ≤ 4 on freeable T (k ≤ 23) |
| **Thm 13.44 (two-run lemma); Counterexample 13.45 to (F1)** (notes §13.20) | `smt/` (z3 + cvc5 Presburger proofs, see `smt/README.md`); `ivcheck.py`: exact option sets for run-structured T by interval arithmetic; `cegar3.py`: candidate-class CEGAR for 3-run pairs; `three_sep.py`: separating-class mining; `scan3b.cpp k ranges…`: bitset scan of 3-run configurations (freeable, jointly free, absorbable pairs); `verify_pair.cpp k y1 y2 runs…`: brute-force common options; `freeset.cpp`, `maxN.cpp` (exact max N(T) over φ); `phi_out.py k runs F`: explicit φ and direct check | two-run lemma for all odd k (unsat in z3 and cvc5); (F1) false at k = 359 (free 0,1,2) and k = 363 (free 2,3,4,5); scans near k ≈ 360: thousands of instances, up to 6 jointly free points, no absorbable pair; max N(T) = 1 + \|F\| |
| **Lemmas 13.46–13.48; Counterexample 13.49 to (F2)** (notes §13.21) | `absorb_dens.cpp k`: exhaustive over T up to rotation, absorbable pairs and triples per \|T\|; `abs_indep.cpp k mlo mhi`: independent brute force (no rotation reduction); `anneal_pair.cpp`, `anneal_triple.cpp`: annealing with X = {0,1} or {0,1,z} fixed (WLOG for prime k); `anneal_abs.cpp`: annealing over T, best pair; `comb_search.cpp k m e`: interval + comb + e extra points; `comb_family.cpp klo khi s xoff`: the comb family; `interval_abs.cpp`: T an interval; `verify_absorb.py k T X`: explicit φ plus direct enumeration of every pair; `analyze_pair.py k T [y1 y2]`: failing classes, compatibility | (F2) false at k = 137 (X = {0,131}, \|T\| = 69), and the family has \|T\| > k/2 for every odd k in 137–197; thresholds: pairs (k − 9)/2, triples (k − 17)/2 for prime k ≤ 31; (F1) false already at k = 51 and k = 61 (prime); max N(T) ≤ 5 throughout; see `results/absorbable_pairs.txt` |
| **Counterexample 13.51; (Ext) realised** (notes §13.22) | `abs_sat.py k m r [--anchor0] [--window N]`: complete SAT (φ variable, pysat/CaDiCaL) for an absorbable r-set with \|T\| ≥ m; `fixphi_sat.py k m r …`: SAT over T, X for piecewise template rules; `staircase.cpp r kmax kmin [prime]`: staircase construction, all pairs enumerated; `staircase_check.py k r a1 s g [--free]`: independent class-by-class check, free points | exact pair thresholds (k − 9)/2 for prime k ≤ 47 (UNSAT proofs); triples with \|T\| > k/2 at k = 401, 451, 501; r jointly absorbable points from k ≈ 44r²; k = 7639: N(T) = 2¹³ > N(∅) = 7640 with \|T\| = 3820; same φ, sparse Z with N(Z) ≥ 2²⁶ |
| collapse gadgets (notes §13.10) | explicit lattices with n = 37, 41, 93, 311, 1681 (`gadget_lattices.py`, next-closure + independent family check) | K2, W2, Single, Int, Ustab and the two-class pattern are **false**; V3m, H1″ and H1 hold in every gadget |
| fibre products (Theorem 13.2) | 222 products of random lattices with equal Max-J closure | `fibre_product_check.py` (pairs) and `fibre_product_check2.py` (amalgamated closure systems) agree |
| independent brute force | all lattices with \|L\| ≤ 9 | identical counts and MK3 statistics (`crosscheck_bruteforce_n_le_9.txt`) |

Equality cases (slack 0) up to n = 16 are exactly C₃, B₂, B₃ and B₄. Among
lattices with |J| ≤ 5 they are exactly C₃ and B₂, …, B₅. Slack −1 occurs for
n ∈ {4, 5, 6, 7, 9, 15} only (n ≤ 16). At n = 15 it occurs for exactly one
lattice, B₄ minus a coatom.

Frankl holds in every case, as it must: it is already known for all
union-closed families with at most 50 members. The computations bear on the
**stronger** statement MK3 and its variants.

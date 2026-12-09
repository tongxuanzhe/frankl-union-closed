# Status board — residual-LP / collapse-charging programme

> **Direction changed (December 2026): see `PARADIGM_SHIFT.md`.** The (TF) programme below is frozen: (TF) is only a necessary condition of Frankl, so it can yield counterexamples but never a proof. Work now targets Frankl itself, through the exact support form |F ∨ F| > |F|, beyond the entropy ceiling ≈ 0.3829.

Companion to `MK3_PAIR_SUM_NOTES.md` §12. Updated at every milestone. Three kinds of statement are kept apart:
- **[proof]**: a theorem or lemma with a written proof. Computations inside it are exact and cross-checked by two programs.
- **[evidence]**: computation without a proof of completeness (samples, searches, float LPs).
- **[conjecture]**: a statement that is believed but not proved.

## U₇,₁₁

**SETTLED** [proof], Theorem 12.11.
- The LP optimum is a recession ray (1373/9555 per residual). It was decoded exactly (`candidates/U7_11_ray.json`, `candidates/U7_11_decode.txt`) and the diagnostics are in `U7_11_DIAGNOSTICS.md`.
- The ray is a ghost of aggregation. It is excluded by the per-residual family structure: collapse charging (Thm 10.3) plus the exact trace bound, max value(P) ≤ −1067/126.
- The SAT realisation branch (plan 2A) is therefore moot for U₇,₁₁: no lattice realises the ray.

## Resistant closures

The blacklist is `computations/candidates/hard_resistant_closures.txt`. Every closure known to resist the residual LP is uniform.

| closure | status |
|---|---|
| U₇,₁₁ | SETTLED, Thm 12.11 |
| U₈,₁₁, U₈,₁₂, U₈,₁₃ | SETTLED, Thm 12.15 |
| **U₉,₁₄** | **SETTLED, Thm 12.19**: the star bound by exact trace-family profiles gives max value ≤ −95/11 on p ∈ [26, 47]; the trace bound covers the other p. Two programs |
| U₉,₁₃, U₁₀,₁₄ | OPEN [evidence]: the plain trace bound is too weak; every sunflower is ≤ −7.6 and annealing finds nothing positive. Next: the exact-profile star bound of §12.15 |
| uniform, k ≥ 15 | Thm 12.13 OBSTRUCTED by sunflowers (Prop. 12.14). The **twin bound** (Lemma 12.17, Thm 12.18) removes the sunflower obstructions of U₉,₁₅, U₁₀,₁₅, U₁₀,₁₆, U₁₁,₁₇ [proof + two programs]; **U₁₀,₁₇ stays positive (+1253/286)**. The criterion itself is still unproved for k ≥ 15 |

Non-uniform closures [evidence]:
- No resistant closure has been found.
- Random dense closures: every residual-only closure is certified exactly (k=7: 5,789 + 738; k=8: 4,346 + 640).
- Directed hill climbs on the LP margin (`counterexample_search/residual_lp_climb.py`; k=8: seeds 21, 22; k=9: seed 31; 90 minutes each): no closure with t > 0 found.

## Global theory (notes §13) — the case-by-case campaign is closed

Elimination of closures one at a time has been **stopped** by decision. The open uniform closures U₉,₁₃,
U₁₀,₁₄ and U₁₀,₁₇ stay open and are not pursued case by case. Work now targets the structure of the set
R(𝒞) of realisable fibre vectors.

| label | statement | status |
|---|---|---|
| Prop. 13.1 | fibre calculus: B is a meet-homomorphism with left adjoint S ↦ m_S; fibres are meet-closed initial segments; L ≅ skeleton ⇔ N(∅) = 1 | [proof] |
| **Thm 13.2** | **fibre products**: L₁ ×_𝒞 L₂ is a lattice with the same Max-J closure, fibres N₁N₂, residual closures G_x ∩ G_y | [proof + two programs, 222 products] |
| Thm 13.3 | **tensor-power trick**: every valid fibre inequality holds for all products and powers, and tropically on top families (Σ_A c ≤ 0) | [proof] |
| Cor. 13.4 | max-injection: N(C) ≤ max_{D ⊆ C∩cl(Cᶜ)} N(D) (max form of Lemma 2.13) | [proof] |
| Cor. 13.6 | unconditional tropical Frankl at 0.618 (via the Gilmer–AHS–CL–Sawin theorem) | [proof] |
| **Thm 13.7** | **amplification**: one lattice whose top family has every point in > half its members ⇒ infinitely many counterexamples of unbounded size | [proof] |
| Prop. 13.8 | top-fibre avoidance H1″ for lattices with one non-maximal join-irreducible, and for distributive lattices | [proof] |
| Prop. 13.9 | under (★), positive top members are served by all of F_∅ ∖ {⊥}; a tropical counterexample needs more non-positive than positive top members | [proof] |
| H1 / H1″ | in every non-atomistic lattice, some m_l (with J₀ below it) lies in no largest-fibre set | **false** (Theorem 13.21): projective-plane hub lattice, q = 5, n = 7,721, top family {∅} ∪ all 31 singletons; q = 7, n = 125,003. Holds for all n ≤ 14 |
| H1′ | (every such l is missed) | **false** from n = 11 |
| Lemma 13.10 | **deletion** of u ∈ J₀: same Max-J closure; fibres with u ≤ m_Z unchanged, others at most halved; N(∅) drops | [proof] |
| Prop. 13.12 / Cor. 13.13 | induction step for V3m when a dominant u exists; V3m (hence H1″) proved when the sets T_v form a chain | [proof] |
| V3m | some u maximal in J₀ has all of T_u = {l : u ≤ m_l} outside the top family (⇒ H1″) | **false** (Theorem 13.21); 0 failures for n ≤ 14 |
| **Thm 13.15** | **core lemma**: a top member Z pulls back bijectively (x ↦ m_Y ∨ γ(x)) onto a top member Y = core(Z) ⊆ Z, and J₀ ∩ ↓m_Z ⊆ ↓m_Y | [proof]; rechecked on all 17.1 M top members with n ≤ 14 and in Python on 39,666 random lattices |
| Cor. 13.16 | a top member with J₀ below m_Z needs a collapsing J₀-join inside its fibre; with no J₀-collapse, H1′ holds | [proof] |
| Lemma 13.17 | two top members with a common pull-back base have the same D = J₀ ∩ ↓m_Z | [proof] |
| **Thm 13.18 / Cor. 13.19** | **no cycle for \|J₀\| ≤ 3**: K2, V3m and H1″ hold for every lattice with \|J₀\| ≤ 3, and whenever dominant deletions reach \|J₀\| ≤ 3 | [proof] |
| K2 / W2 / Int / Ustab / Single | uniqueness regularities of top families (at most one hit u; ∩-closed top families; one core-stable top with J₀ below) | **false** (notes §13.10): explicit gadget lattices with n = 37 (K2, W2, Single), n = 311 (Int, Ustab), n = 1681 (unboundedly many classes); all hold for n ≤ 14, an artefact of small \|J₀\| |
| Lemma 13.20 | top members with the same family of J₀-parts form an ∩-closed class whose least member is their common core | [proof] |
| S, pair bound, P1, Π, witness rules | quantitative strengthenings of V3m | **false** (S fails once at n = 14; the others at n ≤ 13) |
| **Thm 13.21** | **H1, H1″, V3m are false**: cyclic projective plane of order q ≥ 5 as a hub lattice (pairs of atoms collapse onto the absorber of their line); translation symmetry + N({0}) = 2^q ≥ q²+q+2 = N(∅) | [proof + three independent computations] |
| **Prop 13.22** | a point i ∉ cl([k]∖{i}) (extreme point) satisfies Σ σ_i P ≤ 0 for every P ∈ R(𝒞): (TF) cannot fail through it; so (TF) holds over the Boolean closure and every convex geometry, and in a violating hub design every hub is fired by a pair of atoms below other hubs | [proof] (Lemma 2.13 with C = {i}) |
| **Prop 13.23** | large blocks: blowing every atom of a hub design up to r copies, 2^r − 1 > 2^q, gives a top family with a hub in at most half its members (intersections of optimal witnesses + averaging) | [proof]; `block_tf_check.py` (formula vs explicit blow-up, 542,848 cases; conclusion on 271,424 random designs); `tropical_hub.cpp` never above 0.20 |
| **Lemma 13.24** | translation-invariant private designs: closedness of T forces Φ(d) ⊆ K_T(d); if all K_T(d) = {0, d} (Paley sets, random sets) the closure is Boolean and (TF) holds by Prop 13.22 | [proof]; K_T computed by `targeted_T.cpp` |
| **Lemma 13.25** | half-satisfaction: free points of a closed T carry at most half of the rule weight, Σ_free e(y) ≤ ½ Σ_{y∉T} e(y) | [proof] |
| **Lemma 13.26** | transitive reduction: if Aut is transitive on M, s_i(v) = Λ(v)/k with Λ(v) = Σ_{N(Z)=v}(2\|Z\| − k); (TF) ⟺ first non-zero Λ(v) negative ⟺ F_t ≤ ½ for large t | [proof] |
| **Lemma 13.27** | AD inequality for hub fibres: N(Z₁)N(Z₂) ≤ N(Z₁∩Z₂)·2^{q−\|B(Z₁∪Z₂)\|} | [proof] (four functions theorem); `ad_check.py` (fibres computed two ways) |
| **Cor 13.28** | hub-transitive ceiling: N(Z)² ≤ N_max·2^{q(1−\|Z\|/k)²}; top members have \|Z\|/k ≤ 1 − √(ν/q); so (TF) holds when N_max > 2^{q/4}; always N(∅) ≥ q + 1 | [proof]; `ad_check.py` |
| **Thm 13.29** | (TF) holds for every hub design with ≤ 16 atoms and a hub-transitive symmetry group; for all transitive designs conditional on the core C | [proof] (i), (ii); (iii) conditional |
| **Lemma 13.30 / Cor 13.31** | forcing: N(Z∖R) ≥ 2^{\|E_R\|}·#{S ∈ 𝒲(Z) : tgt(S)∩R = ∅}; hubs of a top member that own an atom are fired in ≥ half of its witnesses; with private atoms E\|tgt(S)\| ≥ \|Z\|/2 | [proof]; `forcing_check.py` (1,338,138 designs, 120,298,644 pairs (Z, R)) |
| **Lemmas 13.33–13.35** (notes §13.17) | translation-invariant private-atom class 𝒯_k: free points = positions y with T − y φ-closed; basin of 0 excluded around every point of a witness; \|X\| ≤ \|W\|/2 for every witness T ∪ X | [proof] |
| **Thm 13.36** | (TF) for every hub-transitive design with k = 17 or 19 hubs, one private atom per hub, pair rules: the first in-window cases of C | [proof, computer-assisted]: `pexact.cpp` and `pcheck.cpp`, independent exhaustive checks of N(T) < N(∅) for \|T\| ≥ k/2, plus Reduction 13.32 |
| quantitative lemma in 𝒯_k (§13.17) | closed T, \|T\| ≥ k/2 ⇒ N(T) < N(∅); sharper forms (P) k·N(T) ≤ 2(N(∅) − 1) and (Q) N(T) ≤ i(G[W]) | **[refuted]** (§13.22, Counterexample 13.51): k = 7639 (prime), complete φ, staircase T with \|T\| = 3820 > k/2 and 13 jointly absorbable points, N(T) = 2¹³ = 8192 > N(∅) = 7640 > \|W\| + 1; two independent programs. Blueprint (Ext) realised. Exhaustive k ≤ 19 had no failure. Not a (TF) violation: the same φ has a sparse Z (\|Z\| = 2819) with N(Z) ≥ 2²⁶ |
| **Lemmas 13.37–13.39, Thm 13.40** (notes §13.18) | complete systems, closed \|T\| > k/2: per-class decoupling (φ chosen class by class; (F1) ⟺ no two freeable points are compatible); complement form W − c ⊆ W_y ∪ (W_y − d); arc lemma (T a progression with unit step has no freeable point); betweenness budget \|W ∖ (W+e)\| ≤ b − (m − H) for compatible free points, so for prime k (F1) holds whenever b ≤ m − H + 1 | [proof] |
| (F1) "at most one free point" (§13.18) | complete translation-invariant system on ℤ_k, closed \|T\| > k/2 ⇒ ≤ 1 free point; also (F1-prime), (F1-coset), and (P) in the complete case | **[refuted]** (§13.20, Counterexample 13.45): k = 359 (prime), W = [0,22) ∪ [177,299) ∪ [311,342), three jointly free points under one explicit φ; k = 363: four. Smaller instances (§13.21): k = 61 (prime) and k = 51, \|T\| = (k+1)/2, two jointly free points. Verified by brute force, bitsets and direct pair enumeration. True for every odd k ≤ 33 (exhaustive); thousands of instances near k ≈ 360 |
| **Thm 13.42** (notes §13.19) | sumset bound for all free points F of one complete system: T − F ⊆ R_φ (non-basin set), \|R_φ\| ≤ H + b_φ; prime k: \|F\| ≤ \|R_φ\| − m + 1, and ≤ \|R_φ\| − m once \|F\| ≥ 2 (Cauchy–Davenport, Vosper + arc lemma); any k: Kneser dichotomy, F avoids T + P for P = Stab(T − F) | [proof] |
| **Thm 13.44: two-run lemma** (§13.19–13.20) | W a union of two runs of a unit step ⇒ no freeable point; certificate: one of the classes i+1, ℓ−i, H is hard with no option; the class H never has a third-party option for two-run W | [proof, computer-assisted]: Presburger sentence for all odd k, `unsat` in z3 and in cvc5; encoding checked against brute force (k ≤ 81) and by satisfiable drop-one variants |
| (F2) no jointly absorbable pair (§13.20) | complete system, closed \|T\| > k/2: no X = {y, y′} with all pairs of T ∪ X firing into T | **[refuted]** (§13.21, Counterexample 13.49): k = 137 (prime), T = [3,63) ∪ {100,105,…,135} ∪ {136}, X = {0,131}, explicit φ (0,0,3,4, then 5 on 5–37, then d); verified by direct pair enumeration and bitsets. **Theorem 13.50** [proof]: a comb family refutes (F2) for every odd k ≥ 137, with \|T\| = (k−15)/2 + ⌊(k+23)/20⌋. Max N(T) on the family is 5 (k = 137, 157, 197) |
| **Lemmas 13.46–13.48** (§13.21) | covering form (X absorbable ⟺ ∀d ∃c: W ⊆ (A+c) ∪ (A+c−d), A = W ∖ X); pair-class lemma (the class of y′ − y needs a third-party option); budget: e-runs of W ∖ X ≤ b_φ − (m − H) − 1 | [proof] |
| (Q-dense) N(T) ≤ \|W\| + 1 (§13.21) | complete system, closed \|T\| > k/2 | **[refuted]** (§13.22): k = 7639, N(T) = 8192 > 3820. Absorbable triples with \|T\| > k/2 from k = 401; r points from k ≈ 44r² (staircase); exact SAT thresholds for pairs (k − 9)/2, prime k ≤ 47 |
| (Dom) dense sets are never on top (§13.22) | single-target system on ℤ_k: every closed T with \|T\| ≥ k/2 has a closed Z with \|Z\| < k/2 and N(Z) > N(T); implies (TF_tr) in 𝒯_k | [conjecture]; holds in all examples of §§13.20–13.22 (comb: N(T) = 5 < N(∅); staircase: 2¹³ < 2²⁶) |
| core C (§13.14) | hub-transitive, no extreme hub, q + 1 ≤ N_max ≤ 2^{q/4} ⇒ first non-zero Λ(v) negative; candidate routes: exact exchange inequality (E), forced-set bound (C′) E\|tgt(S)\| < k/4 (§13.15); the m-fold AD route is closed (§13.15) | [conjecture]; the single open step of the transitive-hub (TF) skeleton. Settled for 17 and 19 hubs with private atoms (Thm 13.36). In the translation-invariant private class the sufficient condition of §13.17 (N(T) < N(∅)) is false (§13.22); what is needed there is (Dom). First in-window search (k = 17, 18; 889,122 designs): top family {∅}, no violation. Multi-orbit designs registered, not pursued |
| (TF) | tropical Frankl; implied by Frankl (no longer supported by H1, which is false) | [conjecture]; holds in all lattices with n ≤ 14 and in every gadget; unconditional bound 0.618 (Cor. 13.6). A violation needs k ≥ 7, no extreme points (Prop 13.22) and small blocks (Prop 13.23). Searches of ~1.0 × 10⁸ hub designs (§13.12): no violation. Targeted algebraic constructions (§13.13: Paley-equivariant rules, arcs, boxes, periodic sets) blocked by Lemmas 13.24–13.25 and the convex conflict. Hub-transitive designs: proved for ≤ 16 atoms and whenever N_max > 2^{q/4} (Thm 13.29); the rest is the core C (§13.14) |
| AF-max | fails along the explicit family L₁₃^{×t}, t ≥ 6 | [proof] (n = 13 lattice, `results/tropical_n_le_14.txt`) |

Evidence: `results/tropical_n_le_14.txt`. No eventual (tropical) failure and no fibre-power failure for
t ≤ 8 among the n ≤ 14 lattices. Four 20-minute hill climbs beyond n = 14 found nothing, which is weak
evidence: they only reached |J₀| = 1.

Open:
- (Q1) prove H1: **answered negatively** (Theorem 13.21). The cycle of §13.8 cannot be closed in general;
  Theorem 13.18 / Cor. 13.19 are the classes where V3m does hold;
- (Q2) does (TF) imply Frankl, i.e. can a counterexample always be amplified to a tropical one?
- (Q3) the cone K(𝒞) of log-fibre vectors and its normal fan.

Break-out test for the residual-LP paradigm (§13.7): no closure-determined λ exists for 𝒞 if some
realisable top families have min_λ max_A avg_A λ > 1/2.

## Proved cuts and lemmas

| label | statement | where |
|---|---|---|
| (L), (H) | fibre and residual accounting; interval injections | Lemma 12.2 |
| (B) | β-injections | Lemma 2.13 |
| (P) | pair-count cuts | Lemma 12.6 |
| (Y) | layered lift counts | Lemma 12.9 |
| — | trace lemma: forced sets depend only on the traces | Lemma 12.10; labelled version §12.12 |
| — | **sharing lemma**: the uses of one element form a compatible family | **Lemma 12.12** |
| — | **sharpened collapse charging**: divide by N*_Z (EKR) | **Thm 12.13** |
| — | exact denominators: pay −w(Z)/|F_Z| with the true use family F_Z; condition (iii) holds for all of P | **Lemma 12.16** |
| — | **twin lemma**: an unforced one-point extension Z ∪ {y} needs a witness x that is a twin of y in F_Z | **Lemma 12.17** |
| — | sunflowers have negative twin-bound value (U₉,₁₅, U₁₀,₁₅, U₁₀,₁₆, U₁₁,₁₇) | **Thm 12.18** |

## Certificate library and explicit weight recipes (plan, phase 4)

See notes §12.13. All counts below are exact rational checks [evidence].
- Explicit **free-set recipe**: λ = 1 on [k]∖J₀, where J₀ is the smallest set with 2|C∖J₀| ≤ k − |J₀| for every *free* closed set C (C ⊆ cl(Cᶜ)). No weight is fitted by an LP.
  - k=7: 738/738 certified;
  - k=8: see §12.13.
- **Hitting-set recipe** (J₀ hits every (★)-defect C ∩ cl(Cᶜ) of a positive C) certifies every punctured star P₅…P₉. This reproduces Thm 12.4.
- [conjecture] Conjecture 12.5 in the form 12.5-R: some explicit 0/1 weight vector of this kind certifies every coloop-free closure that the residual LP certifies at all.

## Global monitoring (plan, phase 5)

- H_point hill climbs (`counterexample_search/lift_climb.cpp`) [evidence]:
  - 9 points, seed 101, 400 restarts: best score −0.014;
  - 10 points, seed 202: best score −0.021 (running).
  - No H_point failure found (a failure needs score > 0).

## Assessment (plan, phase 6)

For uniform closures with k ≥ 15, the charging of Thm 12.13 (denominators N*_Z) is provably insufficient (Prop. 12.14, exact). This is between case C and case D of the plan. The missing ingredient is a **multi-residual** argument: residuals that share a low element have the same closure φ above it (proved in §12.10), so heavy sharing forces large confined families. It is now a theorem in the form of Lemma 12.17 (twins). Four of the five sunflower obstructions are gone (Thm 12.18); U₁₀,₁₇ is not. What remains is to put the twin bound into the relaxations that cover all patterns.

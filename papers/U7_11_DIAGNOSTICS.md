# U₇,₁₁: why the residual LP fails, and why the failure is a ghost

Companion to `MK3_PAIR_SUM_NOTES.md` §12.8–12.9. All numbers below are exact unless marked "≈".
Files:
- `computations/residual_lp_decode.py`
- `computations/candidates/U7_11_ray.json`
- `computations/candidates/U7_11_decode.txt`
- `computations/candidates/family_anneal_results.txt`
- `computations/results/trace_bound_U7_11.txt`

## 1. The enemy's plan: the recession ray

The S₁₁-reduced residual LP has all of these cut families:
- (L), (H), (B);
- the pair-count cuts (P);
- the layered lift counts (Y).

At U₇,₁₁ it does not fail at a finite point. It fails along a **recession ray**:
1. Put f_s = 1 + F_s, where F_s is the number of non-skeleton elements on each closed set of size s.
2. Drop the constants.
3. Normalise F₀ = 1.

The maximal average excess along the ray is **1373/9555 > 0**. So, after scaling, the ray beats every constant (W₀ = −2299, f([11]) = 1), and no certificate can exist.

The maximising ray was reconstructed exactly from the active set of the float optimum. All 1,479 rows were re-checked in rational arithmetic: 0 violated, 0 negative variables.

| level s | F_s per set | sets | total | weight 2s−11 | contribution |
|---|---|---|---|---|---|
| 0 | 1 | 1 | 1 | −11 | −11 |
| 1 | 16/231 | 11 | 0.762 | −9 | −6.857 |
| 2 | 496/105105 | 55 | 0.260 | −7 | −1.817 |
| 3 | 496/105105 | 165 | 0.779 | −5 | −3.893 |
| 4 | 496/105105 | 330 | 1.557 | −3 | −4.672 |
| 5 | 496/105105 | 462 | 2.180 | −1 | −2.180 |
| 6 | 16/231 | 462 | 32 | +1 | +32 |

**What the ray simulates.** Each non-skeleton element b with B(b) = ∅ is a residual. Each such residual:
- serves exactly **32** six-sets (the secant cut is tight at q = 31 and 32: Q₀ = 992 = 32·31);
- makes a rigid element on each of the 11 singletons, so it has 11 rigid uses. Only 0.762 singleton elements exist per residual, so each singleton element is shared by about 14 residuals;
- meets its partners only in sets of sizes 2–5. Every such set carries the same tiny density 496/105105.

The elements there **lift every six-set above them**: y(T, C) = f(T) − 1 at every level. So the cost of every pair is handed to the level above, where it is shared again. At the top level (5-sets inside 6-sets) every pair is free.

**Where the cuts are slack.** These families are tight:
- the per-(C, Z) injectivity rows (P: Σu ≤ f − 1);
- the pair-count upper bounds (Q ≤ ΣMu, R ≤ ΣMv);
- the secants at q = p − 1, p.

Lemma 2.13 (B) is never tight (max slack ≈ 37), and (H) is tight only once. So the β-injections are irrelevant to this ray. The ray lives entirely in the space of "who shares which forced element".

## 2. Which penalty it dodges

The LP only knows **aggregated** counts:
- y(T, C), the number of served elements at C whose residual fixes T;
- u, v, the number of those that have a partner meeting C in T.

It never sees the actual family P_b of six-sets served by one residual b. Two things live at the family level:

1. **Confinement beyond pairwise intersections.** For every closed S, φ_b(S) lies in [S, U_P(S)] (Lemma 10.2). Many S are forced (U_P(S) = S) without being an intersection of two served sets. Per residual this is far more than the ray pays.
2. **Coupled partner structure.** Partners C′, C″ of C at the same trace T meet each other in T ∪ (A′ ∩ A″), a 4- or 5-set. So clustering partners at a 3-set, which the LP finds cheapest, makes the *partners* pay at expensive levels (κ₄ = 1/7, κ₅ = 1/6).

## 3. Verdict: ghost

Theorem 10.3 (collapse charging) already **is** the per-residual accounting, with maximal sharing (charge −w(Z)/N_Z per use) built in. Its hypothesis is value(P) ≤ 0 for every pattern P.

- Simulated annealing on the exact confinement-forced objective (`family_value_anneal.cpp`, mode 0) gives a best family of 6 sets with V(P) ≈ −8.95. With only the weaker objective (∩-closure plus rigidity), the best is −4.5. Either way it is far from the LP's +1.58 per residual.
- **Proof** (§12.9 of the notes): for each C ∈ P, the forced subsets of C depend only on the traces Tr(C) = {C ∩ C′}. Each trace of size t carries at most M_t partners. So

    value(P) ≤ p·(1 − H(p − 1)) − 11,

  where H(m) is the minimal forced cost of a trace family with capacity ≥ m. H was computed by exhaustive enumeration of minimal trace families, in exact rationals. It was cross-checked against a direct U_P computation on 831 random (family, member) pairs, with 0 mismatches. The values are:
  - H(0) = 3/14;
  - H(1..5) = 83/126;
  - H(6..10) = 97/126;
  - H(11) = 25/21 > 1.

  Hence max_P value(P) ≤ −1067/126.

**So no lattice realises the ray**, and the SAT/MILP realisation branch (plan, phase 2A) is unnecessary for U₇,₁₁. The candidate missing inequality was not a new lattice axiom: it was the per-residual family structure that Theorem 10.3 already encodes and the LP aggregates away.

## 4. Lessons for the cut library

- An LP over aggregated counts cannot see confinement-forced sets that come from three or more served sets at once. Since the trace characterisation is local to one set C, the natural repair is a **per-C trace cut**: every served element at C pays at least h(Tr(C)), and its partner capacity is bounded by Tr(C).
- The trace bound is weaker than the true family optimum, because it ignores the coupled partner structure of §2.2. Where it fails, the next step is a two-level trace argument (traces of the partners).

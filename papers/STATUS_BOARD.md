# Status board — residual-LP / collapse-charging programme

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
| U₉,₁₃, U₉,₁₄, U₁₀,₁₄ | OPEN: the plain trace bound is too weak; every sunflower is ≤ −7.6 and annealing finds nothing positive, so the criterion is probably true there |
| uniform, k ≥ 15 | criterion OBSTRUCTED: Prop. 12.14, sunflowers |

Non-uniform closures [evidence]:
- No resistant closure has been found.
- Random dense closures: every residual-only closure is certified exactly (k=7: 5,789 + 738; k=8: 4,346 + 640).
- Directed hill climbs on the LP margin (`counterexample_search/residual_lp_climb.py`; k=8: seeds 21, 22; k=9: seed 31; 90 minutes each): no closure with t > 0 found.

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

## Certificate library and explicit weight recipes (plan, phase 4)

See notes §12.13. All counts below are exact rational checks [evidence].
- Explicit **free-set recipe**: λ = 1 on [k]∖J₀, where J₀ is the smallest set with 2|C∖J₀| ≤ k − |J₀| for every *free* closed set C (C ⊆ cl(Cᶜ)). No weight is fitted by an LP.
  - k=7: 738/738 certified;
  - k=8: see §12.13.
- **Hitting-set recipe** (J₀ hits every (★)-defect C ∩ cl(Cᶜ) of a positive C) certifies every punctured star P₅…P₉. This reproduces Thm 12.4.
- [conjecture] Conjecture 12.5 in the form 12.5-R: some explicit 0/1 weight vector of this kind certifies every coloop-free closure that the residual LP certifies at all.

## Global monitoring (plan, phase 5)

- H_point / atomistic sampling: not run in this round.

## Assessment (plan, phase 6)

For uniform closures with k ≥ 15, *per-residual* charging is provably insufficient (Prop. 12.14, exact). This is between case C and case D of the plan. The missing ingredient is a **multi-residual** argument: residuals that share a low element have the same closure φ above it (proved in §12.10), so heavy sharing forces large confined families. It is not yet a theorem.

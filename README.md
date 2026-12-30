# Frankl Union-Closed Sets Conjecture — Verified Results & Certificates

Machine-checked results, exact-arithmetic certificates, and manuscripts on
Frankl's union-closed sets conjecture (1979), produced by an independent
researcher with AI assistance (disclosed below). Every component carries its
own verification status; nothing in this repository is stated at a higher
grade than it has earned.

**Author:** Xuanzhe Tong (independent researcher)
**Contact:** xuanzhetong@gmail.com

## Stable families and entropy growth in the union-closed sets problem

[Read the preprint](papers/stable-families/stable-families.pdf) · [LaTeX](papers/stable-families/stable-families.tex) · [Lean proofs](lean/stable-families/) · [Exact checks](oracles/stable-families/)

The paper gives a counterexample on 98 points to a proposed one-sample inequality for stable families. It proves half-frequency criteria for block restrictions and derives bounds on two-sample growth. The unrestricted Frankl conjecture remains open in this work. Appendix F describes the formal coverage. OpenAI Codex assisted with proof search, calculations, Lean code and drafting.

## Verification status

| Component | Claim | Status |
|---|---|---|
| [Stable families and entropy growth](papers/stable-families/) | Failure of the one-sample comparison, restricted half-frequency theorems and quantitative entropy estimates | The [98-point counterexample](lean/stable-families/Example214.lean) and [independent binary inequality](lean/stable-families/Binary215.lean) have Lean proofs. Additional results use written proofs, Lean lemmas and exact checks as specified in Appendix F. Independent review pending. |
| Height ≤ 5 exclusion | Frankl's conjecture holds for every finite union-closed family of height ≤ 5, via exclusion of all three residual branches (A/B/C) of Tian (2026) | Paper proof (`papers/`). Inequality layer verified in Lean 4 (`lean/Height5FranklExclusion.lean`, exit 0, no `sorry`, axioms `[propext, Classical.choice, Quot.sound]`). Finite range certified by exact rational arithmetic, zero floating point (`oracles/`). **Conditional on Tian, arXiv:2608.25147 (preprint). Cross-family external review pending.** |
| Falsification of the harmonic Hasse-jump weighting (w†) | The weighting w†(i) = Σ_{X≠∅} (1/(|X|·d⁻(X))) Σ_{Y⋖X, i∈X∖Y} 1/|X∖Y| does **not** prove Frankl's conjecture: an explicit twin-cloned distributive lattice (no 1-sets or 2-sets) has Φ† = 9338276371/18718703340 ≈ 0.49887410 < 1/2; all 125/125 three-parameter kernel variants fail likewise | Counterexample verified by exact rational arithmetic (`oracles/`). Method falsified; the conjecture itself is untouched. |
| Boolean disjoint-union bound chain (line A) | Seven theorems, incl. the r = 0 first-order stochastic dominance corollary of the pseudo-complement bijection | Fully verified in Lean 4, single file, no Mathlib dependency, no `sorry`/`admit`, axioms `[propext, Classical.choice, Quot.sound]` (`lean/BooleanDisjointUnionBound.lean`, frozen). |

## Reproduce

- For [stable families](lean/stable-families/README.md), use the pinned Mathlib checkout and Lean 4 v4.36.0-rc1. The supplied driver compiles the modules in import order.
- The standalone Lean files use Lean 4 v4.36.0. Each must pass `lean <file>.lean`.
- **Python certificates:** exact arithmetic only (`fractions.Fraction` /
  integer arithmetic). No result in this repository rests on floating-point
  output.

## Layout

- `lean/` — Lean 4 sources.
- `oracles/` — verification / falsification scripts (Python, SymPy).
- `papers/` — manuscripts (Markdown / LaTeX / PDF).

## AI disclosure

Research assistance: frontier AI models (including Gemini 4 Neon) were used
for proof search, computation, and drafting. All claims are graded by the
verification status above; machine verification was performed with Lean 4
and exact rational arithmetic. Unverified components are labelled as such.

## License

MIT (see `LICENSE`).

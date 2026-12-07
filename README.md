# Frankl Union-Closed Sets Conjecture — Verified Results & Certificates

Machine-checked results, exact-arithmetic certificates, and manuscripts on
Frankl's union-closed sets conjecture (1979), produced by an independent
researcher with AI assistance (disclosed below). Every component carries its
own verification status; nothing in this repository is stated at a higher
grade than it has earned.

**Author:** Xuanzhe Tong (independent researcher)
**Contact:** xuanzhetong@gmail.com

## Verification status

| Component | Claim | Status |
|---|---|---|
| Height ≤ 5 exclusion | Frankl's conjecture holds for every finite union-closed family of height ≤ 5, via exclusion of all three residual branches (A/B/C) of Tian (2026) | Paper proof (`papers/`). Inequality layer verified in Lean 4 (`lean/Height5FranklExclusion.lean`, exit 0, no `sorry`, axioms `[propext, Classical.choice, Quot.sound]`). Finite range certified by exact rational arithmetic, zero floating point (`oracles/`). **Conditional on Tian, arXiv:2608.25147 (preprint). Cross-family external review pending.** |
| Falsification of the harmonic Hasse-jump weighting (w†) | The weighting w†(i) = Σ_{X≠∅} (1/(|X|·d⁻(X))) Σ_{Y⋖X, i∈X∖Y} 1/|X∖Y| does **not** prove Frankl's conjecture: an explicit twin-cloned distributive lattice (no 1-sets or 2-sets) has Φ† = 9338276371/18718703340 ≈ 0.49887410 < 1/2; all 125/125 three-parameter kernel variants fail likewise | Counterexample verified by exact rational arithmetic (`oracles/`). Method falsified; the conjecture itself is untouched. |
| Boolean disjoint-union bound chain (line A) | Seven theorems, incl. the r = 0 first-order stochastic dominance corollary of the pseudo-complement bijection | Fully verified in Lean 4, single file, no Mathlib dependency, no `sorry`/`admit`, axioms `[propext, Classical.choice, Quot.sound]` (`lean/BooleanDisjointUnionBound.lean`, frozen). |
| MK3 (pair-sum Frankl) on small lattices | Every lattice with \|L\| ≤ 15 (171,432,957 lattices) has distinct join-irreducibles u ≠ v with \|↑u\| + \|↑v\| ≤ \|L\|. The same holds for every lattice with at most 5 join-irreducibles. Equality occurs only for C₃ and Boolean lattices in these ranges. The size-16 run is recorded in `computations/results/`. | Exhaustive computation, exact integers (`computations/`). The enumeration matches OEIS A006966 for every n ≤ 15 and an independent brute force for n ≤ 9. **This is evidence for MK3, not a proof of Frankl's conjecture.** |
| MK3 structure | MK3 on K × 2 ⟺ Frankl on K, so MK3 is at least as hard as Frankl. A complement criterion (Prop. 2.9) is given. MaxJ-MK3 (hence Frankl) holds for every lattice with ≤ 6 maximal join-irreducibles, of any size. The case k = 5 is computer-assisted in one step. The case k = 6 uses a classification of 109,826 closure spaces plus exactly verified LP certificates. Also: distributive lattices, height ≤ 3, and glued sums / products in minimal counterexamples. | Paper proofs in `papers/MK3_PAIR_SUM_NOTES.md`; computer steps in `computations/` (`bad_closures.cpp`, `mk3_lp_certificates.py`). Not externally reviewed. |

## Reproduce

- **Lean:** toolchain pinned to Lean 4 v4.36.0. Each file is standalone:
  `lean <file>.lean` must exit 0.
- **Python certificates:** exact arithmetic only (`fractions.Fraction` /
  integer arithmetic). No result in this repository rests on floating-point
  output.

## Layout

- `lean/` — Lean 4 sources.
- `oracles/` — verification / falsification scripts (Python, SymPy).
- `computations/` — exhaustive lattice enumerators and searches (C++ with
  nauty; Python cross-checks) for MK3; outputs in `computations/results/`.
- `papers/` — manuscripts (Markdown / LaTeX / PDF).

## AI disclosure

Research assistance: frontier AI models (including Gemini 4 Neon) were used
for proof search, computation, and drafting. The MK3 computations and notes
(`computations/`, `papers/MK3_PAIR_SUM_NOTES.md`) were produced with Claude
Code (Anthropic). All claims are graded by the
verification status above; machine verification was performed with Lean 4
and exact rational arithmetic. Unverified components are labelled as such.

## License

MIT (see `LICENSE`).

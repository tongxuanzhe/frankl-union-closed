# Lean 4 sources

Toolchain pinned to **Lean 4 v4.36.0**. Every file is standalone (no Mathlib
dependency unless stated) and must compile with bare `lean <file>.lean`
exiting 0, with no `sorry`/`admit` and `#print axioms` reporting only
`[propext, Classical.choice, Quot.sound]`.

Expected files:

- `BooleanDisjointUnionBound.lean` — 1,650 lines, frozen. Seven theorems
  (line A chain: F2 odd-witness lemma through the r = 0 FOSD corollary).
- `Height5FranklExclusion.lean` — 2,599 lines. The inequality/certificate
  layer of the height ≤ 5 exclusion (95 unexpanded statements). Note: the
  top-level theorem is a paper proof; this file verifies its arithmetic core.

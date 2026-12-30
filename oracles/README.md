# Verification & falsification scripts

Python / SymPy scripts. **Exact arithmetic only** (`fractions.Fraction`,
integers, SymPy rationals) — no claim in this repository rests on
floating-point output.

For [stable families and entropy growth](stable-families/), the exact-arithmetic scripts use only the Python standard library. See [reproduction instructions](stable-families/README.md).

Expected scripts:

- `frankl_h5_complete_proof_cert.py` — height ≤ 5 master certification:
  ρc = 4 exclusion, symbolic Branch (A) for R* ≥ 30, exhaustive exact
  certification for R* ∈ [4, 29] (global minimum excess exactly +1).
- `frankl_wdagger_total_kill.py`, `frankl_wdagger_final_burial.py` —
  falsification of the harmonic Hasse-jump weighting w† and all 125
  three-parameter kernel variants (exact rational counterexample:
  Φ† = 9338276371/18718703340 < 1/2).

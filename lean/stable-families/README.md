# Lean verification for Stable families and entropy growth

[Paper](../../papers/stable-families/stable-families.pdf) · [Module order](modules.json) · [Fresh-build driver](replay.py) · [Compilation records](logs/)

## Environment

This directory uses a dedicated toolchain. It is independent of the standalone files in the parent directory.

- Lean 4 via Elan, `leanprover/lean4:v4.36.0-rc1`
- [Mathlib revision 0383cdfb1fadc615e95807a617506e0a4e8a4707](https://github.com/leanprover-community/mathlib4/tree/0383cdfb1fadc615e95807a617506e0a4e8a4707)
- Python 3.10 or later and Git

Use a built checkout of that revision. For a fresh copy, the following commands use a new directory and leave existing Mathlib checkouts untouched.

```sh
git clone https://github.com/leanprover-community/mathlib4.git stable-mathlib
git -C stable-mathlib checkout --detach 0383cdfb1fadc615e95807a617506e0a4e8a4707
cd stable-mathlib
lake exe cache get
cd ..
```

From the repository or extracted source root, replay the two main listings or all nine groups.

```sh
python -B lean/stable-families/replay.py stable-mathlib 214 215 -j 1
python -B lean/stable-families/replay.py stable-mathlib
```

The driver checks the revision and toolchain, compiles modules in dependency order in a fresh temporary directory, checks the number of axiom reports, and rejects any reported dependency outside `propext`, `Classical.choice` and `Quot.sound`. It accepts individual numeric groups and defaults to two Lean threads per process.

## Reading the proof files

| Group | Files | Axiom reports | Main role |
|---|---:|---:|---|
| 187 | 4 | 20 | Resampling and scalar inequalities |
| 192 | 11 | 66 | Binary entropy, derivatives and independent products |
| 204 | 22 | 124 | Common tables and adaptive projection bounds |
| 207 | 32 | 161 | Weighted relative inequality and probability dilation |
| 208 | 19 | 81 | Fixed-weight obstruction and optimal universal constant |
| 211 | 15 | 63 | Optional-coordinate estimates |
| 213 | 25 | 75 | Block masks and local entropy inequalities |
| 214 | 17 | 83 | Finite counterexample and supporting restriction estimates |
| 215 | 2 | 26 | Binary entropy ratio and independent parameters |

Start with [Example214.lean](Example214.lean) for `Frankl214.counterexample_on_98_points` and [Binary215.lean](Binary215.lean) for `Frankl215.sharp_independent`. For group 207 the code uses complemented rows. See [Sharp207.lean](Sharp207.lean) and [Dilation207.lean](Dilation207.lean). The numerical grid is certified separately in [Python](../../oracles/stable-families/).

The 699 reports include supporting lemmas. Earlier groups have archived clean-build logs, and groups 214 and 215 were also rebuilt together with the supplied driver. The manuscript specifies where the written argument is required. No proof of the general Frankl conjecture is claimed.

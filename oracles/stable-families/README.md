# Exact arithmetic for Stable families and entropy growth

Use Python 3.10 or later with its standard library. Leave assertions enabled. From the repository or extracted source root run

```sh
python -B oracles/stable-families/examples.py
python -B oracles/stable-families/cutoffs.py
python -B oracles/stable-families/sections.py
```

- [examples.py](examples.py) enumerates the reference family and a canonical draw, uses rotations for all labelled incidences, and checks the other examples in Section 2. It also performs finite checks of the four-cell and block-clearing estimates. The finite construction itself has a [Lean proof](../../lean/stable-families/Example214.lean).
- [cutoffs.py](cutoffs.py) checks the sign brackets for the two roots, the strict numerical comparisons in Section 6 and the 816 rational inequalities in Appendix B. It imports [slope187.py](slope187.py), which bounds logarithms with a geometric tail and accounts for interpolation and rounding errors.
- [sections.py](sections.py) checks the local example of Section 4, the label drift in Section 7, and the 36- and 65-point examples of Section 8. Large Boolean cubes are counted symbolically.

The log files record successful runs. All comparisons use integers or fractions. The continuous reductions and the interpolation argument are proved in the [paper](../../papers/stable-families/stable-families.pdf).

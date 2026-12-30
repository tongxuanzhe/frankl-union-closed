# Stable families and entropy growth in the union-closed sets problem

Xuanzhe Tong · Research preprint · 31 December 2026

[Read the paper](stable-families.pdf) · [LaTeX source](stable-families.tex) · [Lean 4](../../lean/stable-families/) · [Exact checks](../../oracles/stable-families/)

## Scope

The paper gives a 98-point counterexample to the one-sample comparison in [Long's restriction question](https://github.com/long-mathematics/frankl-union-closed-sets/blob/015c273b971ed0a51c577d5409a70694ca3b2e44/research/full-conjecture/union-products/transfer.md). All sampled families are union-closed and stable. The two-sample product on the same example has mean logarithmic size at least 35 bits. **The general Frankl conjecture remains unresolved in this work.**

Sections 3–6 give restricted half-frequency theorems, a truncated average-size inequality and a lower bound on the growth of exterior products. Sections 7–9 address optional coordinates, upper subfamilies and label information. Section 10 specifies the remaining comparison. Appendices A–E contain the longer arguments. Appendix F records verification scope and instructions.

## Reproduction

Run pdfLaTeX three times in this directory with shell escape disabled to resolve the references and contents. The published PDF also contains a ZIP attachment with the source and checks. The ordinary TeX build produces the document pages. The attachment can also be reconstructed from the three stable-families directories using [package.py](package.py) and PyMuPDF.

The 98-point failure of the one-sample comparison is proved from finite sets in Lean. Other results have varying levels of formal coverage. In particular the 35-bit count and the complete two-sample growth argument use the written proofs. No single proof assistant theorem certifies the entire manuscript.

OpenAI Codex assisted with mathematical exploration, computation, formalization and writing. The preprint awaits independent review. Numbered Lean groups preserve the identifiers in the development records.

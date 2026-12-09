#!/usr/bin/env python3
"""Step 1 of PARADIGM_SHIFT.md: support vs entropy on Chase-Lovett type families.

F = L_k  ∪  U_{>=m}   (all k-sets, plus all sets of size >= m), on [n].
Everything is S_n-symmetric, so all quantities reduce to binomial sums; we use
exact integers (Python big ints) and report natural logs / n.

Reported, per (n, k, m):
  pmax      : max element frequency (all elements equal by symmetry)
  closed    : fraction of ordered pairs (A,B) in F^2 with A∪B in F
  gapSupp   : (ln|F∨F| - ln|F|)/n          (support gap, exact)
  Hind      : H(A∪B)/n under independent uniform A,B   (entropy seen by method)
  Htilt     : best H(A∪B)/n over couplings supported on pairs of k-sets with a
              fixed intersection t (uniform on such pairs) -- the 'tilted' coupling
  lnF       : ln|F|/n
"""
import sys
from math import comb, log
from fractions import Fraction

def run(n, k, m):
    sizes = [k] + [j for j in range(m, n + 1) if j != k]
    F = sum(comb(n, j) for j in sizes)
    # frequency of a fixed element
    num = sum(comb(n - 1, j - 1) for j in sizes)
    pmax = Fraction(num, F)
    inF = set(sizes)
    # union-size distribution of independent uniform pair; ordered pairs count
    # pairs (A,B) with |A|=a,|B|=b,|A∩B|=t : C(n,a) C(a,t) C(n-a,b-t)
    from collections import defaultdict
    U = defaultdict(int)  # union size -> number of ordered pairs
    for a in sizes:
        for b in sizes:
            for t in range(max(0, a + b - n), min(a, b) + 1):
                U[a + b - t] += comb(n, a) * comb(a, t) * comb(n - a, b - t)
    tot = F * F
    closed = Fraction(sum(v for s, v in U.items() if s in inF), tot)
    unions = set(U)  # F∨F is symmetric: all sets of these sizes
    FvF = sum(comb(n, s) for s in unions)
    # H(A∪B): union set uniform within its size (symmetry), so
    # H = H(size) + E[ln C(n,size)]
    H = 0.0
    for s, v in U.items():
        p = v / tot
        H += -p * log(p) + p * log(comb(n, s))
    # tilted: uniform on pairs of k-sets with |A∩B|=t -> union uniform on (2k-t)-sets
    Ht = max(log(comb(n, 2 * k - t)) for t in range(max(0, 2 * k - n), k + 1))
    lnF = log(F)
    return dict(pmax=float(pmax), closed=float(closed),
                gapSupp=(log(FvF) - lnF) / n, Hind=H / n, Htilt=Ht / n,
                lnF=lnF / n, slackInd=(H - lnF) / n, slackTilt=(Ht - lnF) / n)

if __name__ == "__main__":
    psi = (3 - 5 ** 0.5) / 2
    for n in map(int, sys.argv[1:] or ["40", "80", "160", "320"]):
        for dk, dm in [(0, 0), (0, -2), (1, -1)]:
            k = round(psi * n) + dk
            m = round((1 - psi) * n) + dm
            r = run(n, k, m)
            print(f"n={n:4d} k={k:4d} m={m:4d} " +
                  " ".join(f"{x}={r[x]:.5f}" for x in
                           ["pmax", "closed", "lnF", "Hind", "Htilt", "gapSupp", "slackInd", "slackTilt"]))

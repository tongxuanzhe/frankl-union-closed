import sys
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from adaptive_coupling import value2, maxfreq
from math import log
n = int(sys.argv[1]); TOL = 1e-9
tot = nofirst = 0; worst = (9, None)
for mask in range(1, 1 << (1 << n)):
    F = [s for s in range(1 << n) if mask >> s & 1]
    if len(F) < 2 or maxfreq(F, n) >= 0.5: continue
    tot += 1
    best = -9
    for e in range(n):
        # P = sets containing e, Q = sets not containing e, both on [n] minus e
        rest = [j for j in range(n) if j != e]
        proj = lambda s: sum(((s >> j) & 1) << t for t, j in enumerate(rest))
        P = [proj(s) for s in F if s >> e & 1]; Q = [proj(s) for s in F if not s >> e & 1]
        if not P or not Q: continue
        best = max(best, value2(P, Q, n - 1) - log(len(P)))
    if best <= TOL: nofirst += 1
    worst = min(worst, (best, F))
print(f"n={n}: families with maxfreq<1/2: {tot}; no root first-order gain for any e: {nofirst}; min over F of max_e [W(F_e,F_not e)-ln|F_e|] = {worst}")

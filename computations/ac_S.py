import sys
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from adaptive_coupling import value2, union_closed
from math import log
n = int(sys.argv[1]); TOL = 1e-9
tot = fails = 0; ex = []; ucfail = 0
for mask in range(1, 1 << (1 << n)):
    F = [s for s in range(1 << n) if mask >> s & 1]
    if len(F) < 2: continue
    tot += 1; best = -9
    for e in range(n):
        rest = [j for j in range(n) if j != e]
        proj = lambda s: sum(((s >> j) & 1) << t for t, j in enumerate(rest))
        P = [proj(s) for s in F if s >> e & 1]; Q = [proj(s) for s in F if not s >> e & 1]
        if not P: continue
        if not Q: best = max(best, 9); continue
        best = max(best, value2(P, Q, n - 1) - log(len(Q)))
    if best < -TOL:
        fails += 1; ucfail += union_closed(F)
        if len(ex) < 6: ex.append((round(best, 4), F))
print(f"n={n}: families {tot}; S fails on {fails} (union-closed among them: {ucfail}); examples {ex}")

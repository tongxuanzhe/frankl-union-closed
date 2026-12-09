# Root split-then-independent criterion: is there e with W_ind(F_e, F_note) > ln|F_e| ?
# (first-order gain of: A=B, split at the first coordinate e, then independent sampling)
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from adaptive_coupling import value2, maxfreq
from math import log
from itertools import permutations
n = int(sys.argv[1]); TOL = 1e-9
tot = fail = 0; worst = (9, None)
for mask in range(1, 1 << (1 << n)):
    F = [s for s in range(1 << n) if mask >> s & 1]
    if len(F) < 2 or maxfreq(F, n) >= 0.5: continue
    tot += 1; best = -9
    for e in range(n):
        rest = [j for j in range(n) if j != e]
        for order in permutations(rest):
            proj = lambda s: sum(((s >> j) & 1) << t for t, j in enumerate(order))
            P = [proj(s) for s in F if s >> e & 1]; Q = [proj(s) for s in F if not s >> e & 1]
            if not P or not Q: continue
            best = max(best, value2(P, Q, n - 1, indep=True) - log(len(P)))
    if best <= TOL: fail += 1
    worst = min(worst, (round(best, 5), F))
print(f"n={n}: {tot} families with max freq < 1/2; root split-then-independent fails on {fail}; worst {worst}")

# Compare explicit coupling rules against the optimal adaptive DP on all families
# with max frequency < 1/2 (n <= 4, identity order and best order).
import sys, itertools
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from adaptive_coupling import h, maxfreq
from functools import lru_cache
from math import log, exp
def val(F, n, rule, order):
    F = [sum(((s >> e) & 1) << j for j, e in enumerate(order)) for s in F]
    @lru_cache(maxsize=None)
    def mem(i, pre):
        m = (1 << i) - 1; return tuple(s for s in F if s & m == pre)
    @lru_cache(maxsize=None)
    def W(i, a, b):
        if i == n: return 0.0
        Ma, Mb = mem(i, a), mem(i, b)
        x = sum(s >> i & 1 for s in Ma) / len(Ma); y = sum(s >> i & 1 for s in Mb) / len(Mb)
        a1, b1 = a | 1 << i, b | 1 << i
        W11 = W(i+1, a1, b1) if x > 0 and y > 0 else 0
        W10 = W(i+1, a1, b) if x > 0 and y < 1 else 0
        W01 = W(i+1, a, b1) if x < 1 and y > 0 else 0
        W00 = W(i+1, a, b) if x < 1 and y < 1 else 0
        lo, hi = max(0, x+y-1), min(x, y)
        if rule == 'opt':
            L = W11 - W10 - W01 + W00; u = 1/(1+exp(L)) if L < 700 else 0.0
            r = min(hi, max(lo, x+y-u))
        elif rule == 'greedy':   # maximise the local union entropy only
            r = min(hi, max(lo, x+y-0.5))
        elif rule == 'diag':     # A=B while prefixes agree, else maximal overlap
            r = hi
        elif rule == 'ind':
            r = x*y
        elif rule == 'split':    # A=B except at the root coordinate, where greedy
            r = min(hi, max(lo, x+y-0.5)) if i == 0 else (hi if a == b else x*y)
        return h(x+y-r) + r*W11 + (x-r)*W10 + (y-r)*W01 + (1-x-y+r)*W00
    return W(0, 0, 0) - log(len(F))
n = int(sys.argv[1]); TOL = 1e-9
rules = ['opt', 'greedy', 'split', 'ind']
orders = list(itertools.permutations(range(n)))
cnt = {r: 0 for r in rules}; tot = 0; worst = {r: (9, None) for r in rules}
for mask in range(1, 1 << (1 << n)):
    F = [s for s in range(1 << n) if mask >> s & 1]
    if len(F) < 2 or maxfreq(F, n) >= 0.5: continue
    tot += 1
    for r in rules:
        g = max(val(F, n, r, o) for o in orders)
        if g > TOL: cnt[r] += 1
        worst[r] = min(worst[r], (round(g, 5), F))
print(f"n={n}, {tot} families with max freq < 1/2; number with positive gain (best order):")
for r in rules: print(f"  {r:7s} {cnt[r]:5d}   worst {worst[r]}")

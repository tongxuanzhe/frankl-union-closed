import sys, itertools
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from adaptive_coupling import value, maxfreq, union_closed
n = int(sys.argv[1]); TOL = 1e-9
res = []  # (maxfreq, family) for which the method fails (V = lnN for every order)
orders = list(itertools.permutations(range(n)))
for mask in range(1, 1 << (1 << n)):
    F = [s for s in range(1 << n) if mask >> s & 1]
    if len(F) < 2: continue
    mf = maxfreq(F, n)
    if mf >= 0.5: continue
    gain = max(value(F, n, o)[0] - value(F, n, o)[1] for o in orders)
    if gain <= TOL:
        res.append((mf, gain, F))
res.sort()
print("families with maxfreq<1/2 where adaptive method gives NO gain:", len(res))
for r in res[:15]: print(r)

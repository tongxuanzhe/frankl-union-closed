# The zero set Z = {F : V(F) = ln|F| for every element order} (the method gives no gain).
# List its non-union-closed members up to isomorphism (small n), with max frequency.
import sys, os, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from adaptive_coupling import value, union_closed, maxfreq
n = int(sys.argv[1]); TOL = 1e-9
orders = list(itertools.permutations(range(n)))
def canon(F):
    best = None
    for p in orders:
        G = tuple(sorted(sum(((s >> i) & 1) << p[i] for i in range(n)) for s in F))
        if best is None or G < best: best = G
    return best
seen = set(); out = []; minmf = 9
for mask in range(1, 1 << (1 << n)):
    F = [s for s in range(1 << n) if mask >> s & 1]
    if len(F) < 2 or union_closed(F): continue
    c = canon(F)
    if c in seen: continue
    seen.add(c)
    if max(value(F, n, o)[0] - value(F, n, o)[1] for o in orders) <= TOL:
        mf = maxfreq(F, n); minmf = min(minmf, mf)
        out.append((round(mf, 3), [sorted(i for i in range(n) if s >> i & 1) for s in c]))
out.sort()
print(f"n={n}: non-union-closed zero-gain families up to isomorphism: {len(out)}; min max-frequency {minmf}")
for o in out[:40]: print(o)

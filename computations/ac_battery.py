import sys, random, itertools
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from adaptive_coupling import value, maxfreq
def B(sets): return sorted({sum(1 << e for e in s) for s in sets})
fams = {}
for n in [4, 6, 8]:
    fams[f"singletons n={n}"] = (B([[i] for i in range(n)]), n)
    fams[f"empty+singletons n={n}"] = (B([[]] + [[i] for i in range(n)]), n)
    fams[f"perfect matching n={n}"] = (B([[2*i, 2*i+1] for i in range(n//2)]), n)
    fams[f"empty+matching n={n}"] = (B([[]]+[[2*i, 2*i+1] for i in range(n//2)]), n)
    fams[f"cycle edges n={n}"] = (B([[i, (i+1) % n] for i in range(n)]), n)
fams["Fano lines"] = (B([[0,1,3],[1,2,4],[2,3,5],[3,4,6],[4,5,0],[5,6,1],[6,0,2]]), 7)
fams["Fano lines+empty"] = (B([[]]+[[0,1,3],[1,2,4],[2,3,5],[3,4,6],[4,5,0],[5,6,1],[6,0,2]]), 7)
fams["Fano lines+empty+full"] = (B([[]]+[[0,1,3],[1,2,4],[2,3,5],[3,4,6],[4,5,0],[5,6,1],[6,0,2]]+[list(range(7))]), 7)
fams["K4 edges + empty"] = (B([[]]+[list(c) for c in itertools.combinations(range(4), 2)]), 4)
fams["Fano complements (4-sets)"] = (B([[j for j in range(7) if j not in l] for l in [[0,1,3],[1,2,4],[2,3,5],[3,4,6],[4,5,0],[5,6,1],[6,0,2]]]), 7)
random.seed(5)
for name, (F, n) in fams.items():
    mf = maxfreq(F, n)
    orders = [tuple(range(n))] + [tuple(random.sample(range(n), n)) for _ in range(4)]
    g = max(value(F, n, o)[0] - value(F, n, o)[1] for o in orders)
    print(f"{name:28s} N={len(F):3d} maxfreq={mf:.3f} best gain={g:.4f}")

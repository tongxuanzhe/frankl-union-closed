# Search sharing profiles a(x) (piecewise linear, 4 knots) maximizing the SPN-certified constant (grid n).
import numpy as np, sys
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from restricted_spn_cert import certify, hs
n = int(sys.argv[1]); seed = int(sys.argv[2]); xs = np.linspace(0, 1, n)
rng = np.random.default_rng(seed)
knots = np.array([0, 1/3, 2/3, 1])
def const_for(vals, lo=0.380, hi=0.388, it=10):
    a = np.clip(np.interp(xs, knots, vals), 0, 1)
    X = xs[:, None]; Y = xs[None, :]
    K = hs(X * Y + np.outer(a, a) * (np.minimum(X, Y) - X * Y))
    for _ in range(it):
        mid = (lo + hi) / 2; ok, _, _ = certify(mid, xs, K, False)
        if ok: lo = mid
        else: hi = mid
    return lo
best = (const_for(np.full(4, 0.5)), np.full(4, 0.5)); print("start", best, flush=True)
for it in range(60):
    cand = np.clip(best[1] + rng.normal(0, 0.15, 4), 0, 1)
    v = const_for(cand)
    if v > best[0]:
        best = (v, cand); print(f"it {it} c={v:.5f} knots={np.round(cand, 3)}", flush=True)
print("final", best, flush=True)

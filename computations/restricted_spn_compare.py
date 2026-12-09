import numpy as np, sys
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from restricted_spn_cert import certify, hs
knots = np.array([0, 1/3, 2/3, 1]); vals = np.array([float(v) for v in sys.argv[2].split(',')])
for n in [int(v) for v in sys.argv[1].split(',')]:
    xs = np.linspace(0, 1, n); X = xs[:, None]; Y = xs[None, :]
    out = []
    for name, K in [("indep", np.zeros((n, n))),
                    ("shared", hs(X*Y + np.outer(*(2*[np.clip(np.interp(xs, knots, vals), 0, 1)])) * (np.minimum(X, Y) - X*Y)))]:
        lo, hi = 0.380, 0.386
        for _ in range(13):
            mid = (lo + hi) / 2; ok, _, _ = certify(mid, xs, K, False)
            if ok: lo = mid
            else: hi = mid
        out.append(f"{name} {lo:.5f}")
    print(f"n={n}: " + "  ".join(out) + f"   (true indep value psi = 0.381966)", flush=True)

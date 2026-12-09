# Optimistic ceiling for (separable rules + restricted demand + CPD minorants):
# replace the shared kernel by the pointwise maximum g >= any union-bit entropy.
import numpy as np, sys
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from restricted_cutplane import best_c, hs
for n in [int(v) for v in sys.argv[1].split(',')]:
    xs = np.linspace(0, 1, n); X = xs[:, None]; Y = xs[None, :]
    lo = np.maximum(0, X + Y - 1); hi = np.minimum(X, Y)
    Kg = hs(np.clip(0.5, lo, hi))
    c, w = best_c(xs, Kg, False, lo=0.37, hi=0.45, it=12, k3=False)
    print(f"n={n} ceiling (K = g, PSD minorant, restricted, 2-atom laws): c={c:.5f} w0={w}", flush=True)

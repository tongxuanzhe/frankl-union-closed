# Numerical exploration: best constant from the reduction
#   w*OT_g(P) + (1-w)*E_{PxP} h(ST) >= (E x / m) * E h(x)   for all P on [0,1]  (x = zero-prob)
import numpy as np
from scipy.optimize import linprog, minimize
rng = np.random.default_rng(0)
def h(z):
    z = np.clip(z, 1e-300, 1 - 1e-16); return -(z*np.log(z) + (1-z)*np.log1p(-z))
def hs(z):
    z = np.asarray(z, float); out = np.zeros_like(z); m = (z > 0) & (z < 1)
    out[m] = -(z[m]*np.log(z[m]) + (1-z[m])*np.log1p(-z[m])); return out
def g(S, T):
    lo = np.maximum(0, S + T - 1); hi = np.minimum(S, T)
    return hs(np.clip(0.5, lo, hi))
def ot(xs, ps):
    k = len(xs); C = g(xs[:, None], xs[None, :]).ravel()
    A = []; b = []
    for i in range(k):
        r = np.zeros((k, k)); r[i, :] = 1; A.append(r.ravel()); b.append(ps[i])
        c = np.zeros((k, k)); c[:, i] = 1; A.append(c.ravel()); b.append(ps[i])
    res = linprog(C, A_eq=np.array(A), b_eq=np.array(b), bounds=(0, None), method="highs")
    return res.fun if res.status == 0 else np.nan
def ratio(params, k, w):
    q = np.clip(params, -40, 40); xs = 1 / (1 + np.exp(-q[:k])); e = q[k:] - q[k:].max(); ps = np.exp(e); ps /= ps.sum()
    Ex = (ps * xs).sum(); Eh = (ps * hs(xs)).sum()
    if Eh < 1e-9: return 0.0
    lhs = w * ot(xs, ps) + (1 - w) * (ps[:, None] * ps[None, :] * hs(xs[:, None] * xs[None, :])).sum()
    if not np.isfinite(lhs): return 0.0
    return Ex * Eh / max(lhs, 1e-12)  # m must be >= this for all P
def mstar(w, trials=60):
    best = 0
    for k in [1, 2, 3]:
        for _ in range(trials):
            p0 = np.concatenate([rng.normal(0, 2, k), rng.normal(0, 1, k)])
            f = lambda q: -ratio(q, k, w)
            r = minimize(f, p0, method="Nelder-Mead", options={"maxiter": 600, "xatol": 1e-7, "fatol": 1e-10})
            best = max(best, -r.fun)
    return best
import sys
for w in [float(t) for t in sys.argv[1].split(',')]:
    m = mstar(w); print(f"w={w:.2f}  m*={m:.5f}  constant c=1-m*={1-m:.5f}", flush=True)

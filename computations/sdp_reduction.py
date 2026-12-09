# Best constant c = 1-m for the two-rule reduction with minorant class
#   G = M + f 1^T + 1 f^T  (M PSD)   [additive=True]     or   G = M (PSD)  [additive=False]
# Pointwise on a grid (x = zero-probability):
#   G <= K,   2m (w0 h(x_i x_j) + w4 G_ij) >= x_i h(x_j) + x_j h(x_i)
# K(x,y) = h(r), r = xy + a(x)a(y)(min(x,y)-xy)   (Jiang/Liu shared-randomness rule)
import numpy as np, cvxpy as cp, sys
def hs(z):
    z = np.asarray(z, float); out = np.zeros_like(z); m = (z > 0) & (z < 1)
    out[m] = -(z[m]*np.log(z[m]) + (1-z[m])*np.log1p(-z[m])); return out
def feasible(m, xs, K, additive):
    n = len(xs); X = xs[:, None]; Y = xs[None, :]
    H0 = hs(X * Y); R = X * hs(Y) + Y * hs(X)
    M = cp.Variable((n, n), PSD=True); w4 = cp.Variable(); f = cp.Variable(n)
    one = np.ones(n)
    G = M + (cp.outer(f, one) + cp.outer(one, f) if additive else 0)
    t = cp.Variable()
    cons = [w4 >= 0, w4 <= 1, G <= w4 * K, 2 * m * ((1 - w4) * H0 + G) - R >= t, t <= 1]
    p = cp.Problem(cp.Maximize(t), cons)
    try: p.solve(solver="CLARABEL")
    except BaseException: p.solve(solver="SCS", eps=1e-7, max_iters=20000)
    ok = p.status in ("optimal", "optimal_inaccurate") and t.value is not None and t.value >= -1e-7
    return ok, (round(float(w4.value), 4) if w4.value is not None else None)
def best_c(xs, K, additive, lo=0.5, hi=0.75, it=22):
    w = None
    for _ in range(it):
        mid = (lo + hi) / 2; ok, ww = feasible(mid, xs, K, additive)
        if ok: hi, w = mid, ww
        else: lo = mid
    return 1 - hi, w
if __name__ == "__main__":
    n = int(sys.argv[1]); xs = np.linspace(0, 1, n)
    for spec in sys.argv[2:]:
        if spec.startswith("const"):
            al = float(spec[5:]); a = np.full(n, al)
        elif spec.startswith("pw"):     # pw<lo>_<hi>_<b>: a = lo for x < b, hi for x >= b
            lo_, hi_, b_ = map(float, spec[2:].split("_")); a = np.where(xs >= b_, hi_, lo_)
        elif spec.startswith("step"):   # a = al on x >= 1/2, 0 below
            al = float(spec[4:]); a = np.where(xs >= 0.5, al, 0.0)
        X = xs[:, None]; Y = xs[None, :]
        r = X * Y + np.outer(a, a) * (np.minimum(X, Y) - X * Y); K = hs(r)
        c0, w0 = best_c(xs, K, False); c1, w1 = best_c(xs, K, True)
        print(f"n={n} a={spec:10s}  PSD only: c={c0:.5f} (w4={w0})   PSD+additive: c={c1:.5f} (w4={w1})", flush=True)

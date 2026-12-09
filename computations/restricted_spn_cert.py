# Certificate for the restricted reduction on a grid:
#   R = w0 H0 + G - (beta/2)(b1^T + 1b^T) - lam ((x1^T + 1x^T)/2 - (1-c) 11^T) = S + N,
#   S PSD, N >= 0 elementwise, lam >= 0, G = M (+ f1^T + 1f^T) with M PSD, G <= (1-w0) K.
# Then for every P >= 0 with sum P = 1:  P^T(w0 H0 + G)P - beta b^T P >= lam (x^T P - (1-c)) >= 0
# whenever x^T P >= 1-c.
import numpy as np, cvxpy as cp, sys
def hs(z):
    z = np.asarray(z, float); out = np.zeros_like(z); m = (z > 0) & (z < 1)
    out[m] = -(z[m]*np.log(z[m]) + (1-z[m])*np.log1p(-z[m])); return out
def certify(c, xs, K, additive, beta=1.0):
    n = len(xs); one = np.ones(n); H0 = hs(np.outer(xs, xs)); b = hs(xs)
    M = cp.Variable((n, n), PSD=True); f = cp.Variable(n); w0 = cp.Variable(); lam = cp.Variable(n, nonneg=True)
    S = cp.Variable((n, n), PSD=True); N = cp.Variable((n, n), symmetric=True)
    G = M + (cp.outer(f, one) + cp.outer(one, f) if additive else 0)
    R = w0 * H0 + G - (beta / 2) * (np.outer(b, one) + np.outer(one, b)) \
        - (cp.outer(xs - (1 - c), lam) + cp.outer(lam, xs - (1 - c))) / 2
    t = cp.Variable()
    cons = [w0 >= 0, w0 <= 1, G <= (1 - w0) * K, R == S + N, N >= t, t <= 1]
    p = cp.Problem(cp.Maximize(t), cons)
    try: p.solve(solver="CLARABEL")
    except BaseException: p.solve(solver="SCS", eps=1e-9, max_iters=100000)
    ok = p.status in ("optimal", "optimal_inaccurate") and t.value is not None and t.value >= -1e-9
    return ok, (float(w0.value) if w0.value is not None else None), None
if __name__ == "__main__":
    n = int(sys.argv[1]); xs = np.linspace(0, 1, n)
    for spec in sys.argv[2:]:
        if spec == "indep": K = np.zeros((n, n))
        else:
            if spec.startswith("const"): a = np.full(n, float(spec[5:]))
            else:
                lo_, hi_, b_ = map(float, spec[2:].split("_")); a = np.where(xs >= b_, hi_, lo_)
            X = xs[:, None]; Y = xs[None, :]
            K = hs(X * Y + np.outer(a, a) * (np.minimum(X, Y) - X * Y))
        lo, hi, w = 0.36, 0.40, None
        for _ in range(14):
            mid = (lo + hi) / 2; ok, ww, ll = certify(mid, xs, K, False)
            if ok: lo, w = mid, (ww, ll)
            else: hi = mid
        print(f"n={n} a={spec:14s} SPN-certified c={lo:.5f}  (w0, lam)={w}", flush=True)

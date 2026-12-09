# Restricted distributional reduction by cutting planes.
# Requirement: for every law P (atoms on the grid) with sum_k P_k x_k >= 1-c:
#     w0 P^T H0 P + P^T G P - beta * sum_k P_k h(x_k) >= 0,
# with G = M + f1^T + 1f^T (M PSD; f optional), G <= (1-w0) K.
import numpy as np, cvxpy as cp, sys, itertools
def hs(z):
    z = np.asarray(z, float); out = np.zeros_like(z); m = (z > 0) & (z < 1)
    out[m] = -(z[m]*np.log(z[m]) + (1-z[m])*np.log1p(-z[m])); return out
def solve_master(cuts, n, H0, K, b, beta, additive):
    one = np.ones(n)
    M = cp.Variable((n, n), PSD=True); f = cp.Variable(n); w0 = cp.Variable(); t = cp.Variable()
    G = M + (cp.outer(f, one) + cp.outer(one, f) if additive else 0)
    cons = [w0 >= 0, w0 <= 1, G <= (1 - w0) * K, t <= 1]
    for P in cuts:
        Q = np.outer(P, P)
        cons.append(w0 * float(np.sum(Q * H0)) + cp.sum(cp.multiply(Q, G)) - beta * float(P @ b) >= t)
    p = cp.Problem(cp.Maximize(t), cons)
    try: p.solve(solver="CLARABEL")
    except BaseException: p.solve(solver="SCS", eps=1e-9, max_iters=100000)
    Gv = M.value + ((np.outer(f.value, one) + np.outer(one, f.value)) if additive else 0)
    return float(t.value), float(w0.value), Gv
def oracle(A, b, xs, c, beta, k3=True):
    """most violated P with <= 3 atoms on the grid; returns (value, P)."""
    n = len(xs); best = (np.inf, None)
    lin = beta * b
    for i in range(n):
        if xs[i] >= 1 - c:
            v = A[i, i] - lin[i]
            if v < best[0]: P = np.zeros(n); P[i] = 1; best = (v, P)
    S = np.linspace(0, 1, 201)
    for i, j in itertools.combinations(range(n), 2):
        mean = S * xs[i] + (1 - S) * xs[j]; ok = mean >= 1 - c - 1e-12
        if not ok.any(): continue
        val = S**2 * A[i, i] + 2 * S * (1 - S) * A[i, j] + (1 - S)**2 * A[j, j] - S * lin[i] - (1 - S) * lin[j]
        val[~ok] = np.inf; k = int(np.argmin(val))
        if val[k] < best[0]: P = np.zeros(n); P[i] = S[k]; P[j] = 1 - S[k]; best = (val[k], P)
    if k3:
        T = [(s, u) for s in np.linspace(0, 1, 41) for u in np.linspace(0, 1, 41) if s + u <= 1 + 1e-12]
        T = np.array(T); s, u = T[:, 0], T[:, 1]; v = 1 - s - u
        for i, j, l in itertools.combinations(range(n), 3):
            mean = s * xs[i] + u * xs[j] + v * xs[l]; ok = mean >= 1 - c - 1e-12
            if not ok.any(): continue
            val = (s*s*A[i,i] + u*u*A[j,j] + v*v*A[l,l] + 2*s*u*A[i,j] + 2*s*v*A[i,l] + 2*u*v*A[j,l]
                   - s*lin[i] - u*lin[j] - v*lin[l])
            val[~ok] = np.inf; k = int(np.argmin(val))
            if val[k] < best[0]: P = np.zeros(n); P[i] = s[k]; P[j] = u[k]; P[l] = v[k]; best = (val[k], P)
    return best
def feasible(c, xs, K, additive, beta=1.0, iters=300, k3=True):
    n = len(xs); H0 = hs(np.outer(xs, xs)); b = hs(xs)
    cuts = []
    for i in range(n):
        if xs[i] >= 1 - c: P = np.zeros(n); P[i] = 1; cuts.append(P)
    for it in range(iters):
        t, w0, G = solve_master(cuts, n, H0, K, b, beta, additive)
        if t < -1e-9: return False, w0
        A = w0 * H0 + G
        val, P = oracle(A, b, xs, c, beta, k3)
        if val >= -1e-9: return True, w0
        cuts.append(P)
    return False, w0
def best_c(xs, K, additive, lo=0.37, hi=0.40, it=12, k3=True):
    w = None
    for _ in range(it):
        mid = (lo + hi) / 2; ok, ww = feasible(mid, xs, K, additive, k3=k3)
        if ok: lo, w = mid, ww
        else: hi = mid
    return lo, w
if __name__ == "__main__":
    n = int(sys.argv[1]); k3 = sys.argv[2] == "k3"; xs = np.linspace(0, 1, n)
    for spec in sys.argv[3:]:
        if spec == "indep": K = np.zeros((n, n))
        else:
            if spec.startswith("const"): a = np.full(n, float(spec[5:]))
            else:
                lo_, hi_, b_ = map(float, spec[2:].split("_")); a = np.where(xs >= b_, hi_, lo_)
            X = xs[:, None]; Y = xs[None, :]
            K = hs(X * Y + np.outer(a, a) * (np.minimum(X, Y) - X * Y))
        c0, w0 = best_c(xs, K, False, k3=k3)
        print(f"n={n} k3={k3} a={spec:14s} PSD: c={c0:.5f} (w0={w0})", flush=True)

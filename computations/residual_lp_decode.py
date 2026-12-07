#!/usr/bin/env python3
"""Decode why the S_k-reduced residual LP (residual_lp_uniform.py, with (P) and (Y) cuts) fails to
certify a uniform closure U_{r,k}.  Notes section 12.8.

The LP fails ("margin 1") either at a finite point or along a recession ray.  For U_{r,k} the
relevant object is the ray: put f_s = 1 + F_s (F_s = number of NON-skeleton elements per closed set of
size s) and drop all constants.  The homogeneous system
     A d <= 0,   E d = 0,   d >= 0 (bounded-below variables),   F_FULL = 0
is the recession cone.  A direction with ex(d) > 0 means: scaling it up eventually beats every
constant, so no certificate exists.  We normalise F_0 = 1 (one non-skeleton element with B = 0)
and maximise ex(d) = average excess per unit.

Output: the maximising ray, reconstructed EXACTLY (rational arithmetic, from the active set of the
float optimum), every constraint re-checked exactly, row slacks by family, and a structure report.
Usage: python3 residual_lp_decode.py r k out.json"""
import sys, json
from fractions import Fraction as Fr
from math import comb
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
sys.path.insert(0, __file__.rsplit('/', 1)[0] if '/' in __file__ else '.')
import residual_lp_uniform as RU


def exact_from_active(keys, rows, eqs, x, tol=1e-7):
    """Rational point satisfying, with equality, every row active at the float point x, the
    equalities, and x_j = 0 where x_j ~ 0; remaining freedom fixed at rounded float values."""
    n = len(keys); idx = {kk: i for i, kk in enumerate(keys)}
    sysrows = []
    def val(rr): return sum(float(v) * x[idx[kk]] for kk, v in rr.items())
    for rr, rhs in eqs: sysrows.append((rr, Fr(rhs)))
    for rr, rhs in rows:
        if abs(val(rr) - float(rhs)) < tol * (1 + abs(float(rhs))): sysrows.append((rr, Fr(rhs)))
    for kk in keys:
        if abs(x[idx[kk]]) < tol: sysrows.append(({kk: 1}, Fr(0)))
    # Gaussian elimination (exact) -> reduced row echelon form
    M = []
    for rr, rhs in sysrows:
        v = [Fr(0)] * (n + 1)
        for kk, c in rr.items(): v[idx[kk]] += Fr(c)
        v[n] = rhs; M.append(v)
    piv = []; rI = 0
    for c in range(n):
        p = next((i for i in range(rI, len(M)) if M[i][c] != 0), None)
        if p is None: continue
        M[rI], M[p] = M[p], M[rI]
        pv = M[rI][c]; M[rI] = [a / pv for a in M[rI]]
        for i in range(len(M)):
            if i != rI and M[i][c] != 0:
                f = M[i][c]; M[i] = [a - f * b for a, b in zip(M[i], M[rI])]
        piv.append(c); rI += 1
        if rI == len(M): break
    for i in range(rI, len(M)):
        if M[i][n] != 0: return None                      # inconsistent active set
    sol = [None] * n
    free = [c for c in range(n) if c not in piv]
    for c in free: sol[c] = Fr(float(x[c])).limit_denominator(10**6)
    for i, c in enumerate(piv):
        sol[c] = M[i][n] - sum(M[i][f] * sol[f] for f in free)
    return sol


def main(r, k, out):
    labels = []
    rows, eqs, exrow = RU.build(r, k, True, True, labels)
    fkeys = [('f', s) for s in range(r)] + [('f', 'F')]
    keys = sorted({kk for rr, _ in rows + eqs for kk in rr} | set(exrow), key=str)
    # homogeneous rows: f -> F (same coefficients), constants dropped, F_FULL = 0
    hrows = [(rr, 0) for rr, _ in rows]
    heqs = [(rr, 0) for rr, _ in eqs] + [({('f', 'F'): 1}, 0), ({('f', 0): 1}, 1)]   # F_0 = 1
    idx = {kk: i for i, kk in enumerate(keys)}; n = len(keys)
    def mat(rs):
        A = lil_matrix((len(rs), n))
        for t, (rr, _) in enumerate(rs):
            for kk, v in rr.items(): A[t, idx[kk]] = float(v)
        return A.tocsr()
    c = np.zeros(n)
    for kk, v in exrow.items(): c[idx[kk]] = -float(v)
    res = linprog(c, A_ub=mat(hrows), b_ub=np.zeros(len(hrows)), A_eq=mat(heqs),
                  b_eq=np.array([float(v) for _, v in heqs]), bounds=[(0, None)] * n, method="highs")
    if res.status == 3:
        print("ray LP unbounded even with F_0 = 1 (direction without non-skeleton elements at B = 0)")
    if res.status != 0:
        print("status", res.status, res.message); return
    x = res.x
    sol = exact_from_active(keys, hrows, heqs, x)
    if sol is None: print("exact reconstruction failed"); return
    S = dict(zip(keys, sol))
    # exact checks
    viol = []
    for (rr, _), lab in zip(hrows, labels):
        lhs = sum(Fr(v) * S[kk] for kk, v in rr.items())
        if lhs > 0: viol.append((str(lab), str(lhs)))
    for rr, rhs in heqs:
        if sum(Fr(v) * S[kk] for kk, v in rr.items()) != Fr(rhs): viol.append(("eq", str(rr)))
    neg = [str(kk) for kk in keys if S[kk] < 0]
    exv = sum(Fr(v) * S[kk] for kk, v in exrow.items())
    print(f"U{r},{k}: recession ray with F_0 = 1: average excess per unit ex = {exv} (= {float(exv):.6f});"
          f" exact check: {len(viol)} violated rows, {len(neg)} negative variables")
    # slacks by family
    fam = {}
    for (rr, _), lab in zip(hrows, labels):
        sl = -sum(Fr(v) * S[kk] for kk, v in rr.items())
        f = lab[0]; d = fam.setdefault(f, [0, 0, Fr(0)])
        d[0] += 1; d[1] += (sl == 0); d[2] = max(d[2], sl)
    # structure
    lev = {s: S[('f', s)] for s in range(r)}
    print("level s | non-skeleton per set F_s | sets C(k,s) | total | weight 2s-k | contribution to sum_i ex_i")
    for s in range(r):
        tot = lev[s] * comb(k, s)
        print(f"  {s:2d} | {float(lev[s]):10.4f} | {comb(k, s):5d} | {float(tot):12.3f} | {2*s-k:3d} | {float(tot*(2*s-k)):12.3f}")
    print("constraint families: rows / tight / max slack")
    for f, (a, b, m) in sorted(fam.items()): print(f"  {f:16s} {a:6d} {b:6d} {float(m):.4g}")
    nz = {str(kk): [str(v), float(v)] for kk, v in S.items() if v != 0}
    json.dump({"closure": f"U{r},{k}", "normalisation": "F_0 = f(empty) - 1 = 1",
               "average_excess_per_unit": [str(exv), float(exv)],
               "violations": viol, "negative": neg, "variables": nz,
               "families": {f: {"rows": a, "tight": b, "max_slack": str(m)} for f, (a, b, m) in fam.items()},
               "tight_rows": [str(l) for (rr, _), l in zip(hrows, labels)
                              if sum(Fr(v) * S[kk] for kk, v in rr.items()) == 0 and any(S[kk] != 0 for kk in rr)]},
              open(out, 'w'), indent=1)
    print("written", out)
    for kk in keys:
        if S[kk] != 0 and kk[0] != 'f': print("  ", kk, S[kk], f"({float(S[kk]):.4f})")


if __name__ == "__main__":
    main(int(sys.argv[1]), int(sys.argv[2]), sys.argv[3])

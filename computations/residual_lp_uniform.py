#!/usr/bin/env python3
"""Residual LP (notes section 12), reduced by the symmetry group S_k, for a uniform closure U_{r,k}
(closed sets: all sets of size <= r-1, and [k]).

The LP of residual_lp.py is invariant under S_k, and so is the set of points coming from lattices.
If a lattice with Max-J closure U_{r,k} had every ex_i >= 1, averaging its point (f, x, u, Q) over S_k
would give a feasible S_k-invariant point.  So it suffices to show that the invariant LP is
infeasible.  Invariant variables (orbit representatives):
    f_s            f(C) for |C| = s (s <= r-1); f([k]) = 1
    X_{d,c}        x(D,C), |D| = d, |C| = c
    U_{d,z,c}      u(D,C,Z), D subset Z subset C           (pair-count cuts (P))
    Q_d            Q_D, |D| = d
Each constraint orbit is represented by one row, written out by brute force over subsets for one
representative, and then every variable is replaced by its orbit variable.

Usage: python3 residual_lp_uniform.py r k [pairs(0/1)] [layered(0/1)]
Prints the LP margin max min_i ex_i and the exactly verified certificate bound G (G < 1: proved)."""
import sys
from fractions import Fraction as Fr
from math import comb
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix


def build(r, k, pairs, layered=False, labels=None):
    FULL = (1 << k) - 1
    pc = lambda S: bin(S).count('1')
    closed = lambda S: pc(S) <= r - 1 or S == FULL
    cl = lambda S: S if closed(S) else FULL
    first = lambda m: (1 << m) - 1                     # {0, ..., m-1}
    def subsets(S):
        T = S
        while True:
            yield T
            if T == 0: return
            T = (T - 1) & S
    fkey = lambda S: ('f', 'F') if S == FULL else ('f', pc(S))
    def U0(C): return C & cl(FULL & ~C)
    def compatible(D, C):
        top_ok = True
        for Z in subsets(C):
            if cl(Z | D) & ~(C & cl(Z | (FULL & ~C))): return False
        return top_ok
    cs = range(1, r)                                   # sizes of closed C not in {0, FULL}
    xs = {}                                            # orbit (d, c) -> number of D per C
    for c in cs:
        C = first(c)
        for D in subsets(U0(C)):
            if compatible(D, C): xs[(pc(D), c)] = xs.get((pc(D), c), 0) + 1
    rows, eqs = [], []                                 # rows: (dict, rhs) meaning dict.v <= rhs
    def add(lab, row):                                 # labels (optional) run parallel to rows
        rows.append(row)
        if labels is not None: labels.append(lab)
    # (L)  f_c - sum_d (#D of size d) X_{d,c} = 1
    for c in cs:
        r_ = {('f', c): 1}
        for (d, c2), m in xs.items():
            if c2 == c: r_[('x', d, c)] = -m
        eqs.append((r_, 1))
    # (H)  representative C = first(c), Z = first(z), D0 any compatible subset of U0(C)
    for c in cs:
        C = first(c); Cc = FULL & ~C
        Ds = [D for D in subsets(U0(C)) if compatible(D, C)]
        for z in range(0, c):
            Z = first(z); top = C & cl(Z | Cc)
            I = {D: frozenset(Y for Y in subsets(top) if closed(Y) and Y & cl(Z | D) == cl(Z | D)) for D in Ds}
            seen = set()
            for D0 in Ds:
                key = (pc(D0 & Z), pc(D0 & ~Z))        # orbit of D0 under Stab(Z, C)
                if key in seen: continue
                seen.add(key)
                if C in I[D0]: continue
                r_ = {}
                for D in Ds:
                    if I[D] <= I[D0]: r_[('x', pc(D), c)] = r_.get(('x', pc(D), c), 0) + 1
                for Y in I[D0]: r_[fkey(Y)] = r_.get(fkey(Y), 0) - 1
                add(('H', c, z, key), (r_, -len(I[D0])))
    # (B)  Lemma 2.13: representative C = first(c); Y up to Stab(C) by (|Y & C|, |Y - C|)
    allclosed = [S for S in range(FULL + 1) if closed(S)]
    for c in cs:
        C = first(c); Zb = cl(FULL & ~C)
        seen = set()
        for Y in allclosed:
            if Y & Zb != Y or (C & Zb) & ~Y: continue
            key = (pc(Y & C), pc(Y & ~C))
            if key in seen: continue
            seen.add(key)
            r_ = {}
            for C1 in allclosed:
                if C1 & C == C and (C1 & Zb) & ~Y == 0: r_[fkey(C1)] = r_.get(fkey(C1), 0) + 1
            for C2 in allclosed:
                if C2 & Y == C2: r_[fkey(C2)] = r_.get(fkey(C2), 0) - 1
            add(('B', c, key), (r_, 0))
    # (P)  pair-count cuts inside K = positive closed sets
    if pairs:
        K = [c for c in cs if 2 * c > k]
        Ms = {}                                        # (d, z, c) -> M_D(C, Z)
        for c in K:
            C = first(c)
            for D in subsets(U0(C)):
                if not compatible(D, C): continue
                d = pc(D)
                if any(key[0] == d and key[2] == c for key in Ms): continue
                cnt = {}
                for C2 in range(FULL + 1):
                    if C2 == C or pc(C2) not in K: continue
                    if D & ~U0(C2) or not compatible(D, C2): continue
                    if cl(FULL & ~C2) & ~C == 0 or cl(FULL & ~C) & ~C2 == 0: continue
                    z = pc(C & C2); cnt[z] = cnt.get(z, 0) + 1
                for z, m in cnt.items():
                    Ms[(d, z, c)] = Fr(m, comb(c - d, z - d))      # per Z of size z with D <= Z <= C
        for (d, z, c), M in Ms.items():
            add(('P:u<=x', d, z, c), ({('u', d, z, c): 1, ('x', d, c): -1}, 0))
        ds = sorted(set(d for (d, z, c) in Ms))
        for d in ds:
            r_ = {('Q', d): 1}
            for (d2, z, c), M in Ms.items():
                if d2 == d: r_[('u', d, z, c)] = -comb(k - d, c - d) * comb(c - d, z - d) * M
            add(('P:Q<=sumMu', d), (r_, 0))
            T = {('x', d, c): comb(k - d, c - d) for c in K if ('x', d, c) in {('x',) + kk for kk in xs}}
            Tmax = sum(T.values())
            for q in range(1, Tmax + 1):
                r_ = {key: 2 * q * v for key, v in T.items()}
                r_[('f', d)] = r_.get(('f', d), 0) - q * (q + 1)
                r_[('Q', d)] = -1
                add(('P:secant', d, q), (r_, -q * (q + 1)))
        zc = sorted(set((z, c) for (d, z, c) in Ms))
        for z, c in zc:
            r_ = {('u', d, z, c): comb(z, d) for (d, z2, c2) in Ms if (z2, c2) == (z, c)}
            r_[('f', z)] = r_.get(('f', z), 0) - 1
            add(('P:sum_u<=f-1', z, c), (r_, -1))
    # (Y) layered lift counts (notes 12.7).  y(S,C) = #{non-skeleton a with B(a) = C : phi_{rho(a)}(S) = S},
    #     for C in K (positive), closed S strictly inside C.  Equivalently #{g at level S : C in Lift(g)}.
    #     y(S,C) <= f(C) - 1,  y(S,C) <= f(S) - 1,  y(D,C) >= x(D,C);
    #     T_S = sum_C y(S,C);  R_S = sum_g |Lift(g)|(|Lift(g)| - 1) >= 2q T_S - q(q+1)(f(S) - 1);
    #     R_S <= sum_C [ Mfree(S,C) y(S,C) + sum_{S < T < C} M(S,T,C) v(S,T,C) ],  v <= y(S,C), v <= y(T,C).
    if layered:
        K = [c for c in cs if 2 * c > k]
        Mfree, Mpaid = {}, {}
        for c in K:
            C = first(c)
            for s_ in range(0, c):
                S = first(s_); cnt = {}
                for C2 in range(FULL + 1):
                    if C2 == C or pc(C2) not in K or C2 & S != S: continue
                    if cl(S | (FULL & ~C2)) & ~C == 0 or cl(S | (FULL & ~C)) & ~C2 == 0: continue
                    t = pc(C & C2); cnt[t] = cnt.get(t, 0) + 1
                Mfree[(s_, c)] = cnt.get(s_, 0) + cnt.get(c, 0)
                for t, m in cnt.items():
                    if s_ < t < c: Mpaid[(s_, t, c)] = Fr(m, comb(c - s_, t - s_))
                add(('Y:y<=f(C)-1', s_, c), ({('y', s_, c): 1, ('f', c): -1}, -1))
                add(('Y:y<=f(S)-1', s_, c), ({('y', s_, c): 1, ('f', s_): -1}, -1))
                if ('x', s_, c) in {('x',) + kk for kk in xs}:
                    add(('Y:x<=y', s_, c), ({('x', s_, c): 1, ('y', s_, c): -1}, 0))
        for (s_, t, c) in Mpaid:
            add(('Y:v<=y(S)', s_, t, c), ({('v', s_, t, c): 1, ('y', s_, c): -1}, 0))
            add(('Y:v<=y(T)', s_, t, c), ({('v', s_, t, c): 1, ('y', t, c): -1}, 0))
        for s_ in sorted(set(a for (a, c) in Mfree)):
            Tr = {('y', s_, c): comb(k - s_, c - s_) for c in K if c > s_}
            r_ = {('R', s_): 1}
            for c in K:
                if c <= s_: continue
                r_[('y', s_, c)] = r_.get(('y', s_, c), 0) - comb(k - s_, c - s_) * Mfree[(s_, c)]
                for (a, t, c2), M in Mpaid.items():
                    if a == s_ and c2 == c:
                        r_[('v', s_, t, c)] = -comb(k - s_, c - s_) * comb(c - s_, t - s_) * M
            add(('Y:R<=sumMv', s_), (r_, 0))
            for q in range(1, sum(Tr.values()) + 1):
                r_ = {key: 2 * q * v for key, v in Tr.items()}
                r_[('f', s_)] = r_.get(('f', s_), 0) - q * (q + 1)
                r_[('R', s_)] = -1
                add(('Y:secant', s_, q), (r_, -q * (q + 1)))
    # (F)  ex_0 = sum_s f_s (2 C(k-1, s-1) - C(k, s)) + f_FULL  >= t
    exrow = {('f', s): 2 * comb(k - 1, s - 1) - comb(k, s) if s >= 1 else -1 for s in range(0, r)}
    exrow[('f', 'F')] = 1
    return rows, eqs, exrow


def solve(r, k, pairs, eps=0.0, layered=False):
    rows, eqs, exrow = build(r, k, pairs, layered)
    keys = sorted({kk for rr, _ in rows + eqs for kk in rr} | set(exrow), key=str)
    idx = {kk: i for i, kk in enumerate(keys)}; n = len(keys); tj = n
    def mat(rs, extra=None):
        A = lil_matrix((len(rs), n + 1))
        for t, (rr, _) in enumerate(rs):
            for kk, v in rr.items(): A[t, idx[kk]] = float(v)
        return A.tocsr()
    A = mat(rows); b = [float(v) for _, v in rows]
    # ex row:  t - ex(v) <= 0
    Ar = lil_matrix((1, n + 1))
    for kk, v in exrow.items(): Ar[0, idx[kk]] = -float(v)
    Ar[0, tj] = 1
    from scipy.sparse import vstack
    A = vstack([A, Ar.tocsr()]); b.append(0.0)
    bounds = []
    for kk in keys:
        if kk == ('f', 'F'): bounds.append((1, 1))
        elif kk[0] == 'f': bounds.append((1, None))
        else: bounds.append((0, None))
    bounds.append((None, 1))
    c = np.full(n + 1, -eps); c[tj] = -1
    res = linprog(c, A_ub=A, b_ub=np.array(b), A_eq=mat(eqs), b_eq=np.array([float(v) for _, v in eqs]),
                  bounds=bounds, method="highs")
    if res.status != 0: return None, None
    margin = res.x[tj]
    # exact certificate: g(v) = ex(v) - sum mu_r (A_r v - b_r) + sum nu (eq - rhs); lambda = 1 (symmetric)
    mu = [max(Fr(0), Fr(float(-m)).limit_denominator(10**9)) for m in res.ineqlin.marginals]
    lam = mu[-1]
    if lam == 0: return margin, None
    mu = [m / lam for m in mu[:-1]]
    coef = {kk: Fr(0) for kk in keys}; c0 = Fr(0)
    for kk, v in exrow.items(): coef[kk] += Fr(v)
    for m, (rr, rhs) in zip(mu, rows):
        if m == 0: continue
        for kk, v in rr.items(): coef[kk] -= m * Fr(v)
        c0 += m * Fr(rhs)
    for rr, rhs in eqs:                                  # f_c - sum m X = 1 : choose nu exactly
        fk = [kk for kk, v in rr.items() if v > 0][0]; xk = [kk for kk, v in rr.items() if v < 0]
        nu = max([coef[kk] / Fr(-rr[kk]) for kk in xk], default=-coef[fk])
        for kk, v in rr.items(): coef[kk] += nu * Fr(v)
        c0 -= nu * Fr(rhs)
    G = c0
    for kk, (lo, hi) in zip(keys, bounds[:-1]):
        if hi is not None and lo == hi: G += coef[kk] * lo; continue
        if coef[kk] > 0: return margin, None
        G += coef[kk] * lo
    return margin, G


if __name__ == "__main__":
    r, k = int(sys.argv[1]), int(sys.argv[2]); pairs = len(sys.argv) > 3 and sys.argv[3] == '1'
    layered = len(sys.argv) > 4 and sys.argv[4] == '1'
    m, G = solve(r, k, pairs, 0.0, layered)
    if not (G is not None and G < 1):
        for eps in (1e-6, 1e-8):
            m2, G = solve(r, k, pairs, eps, layered)
            if G is not None and G < 1: break
    print(f"U{r},{k} pairs={pairs} layered={layered}: LP margin={m}  exact G={G}  certified={G is not None and G < 1}", flush=True)

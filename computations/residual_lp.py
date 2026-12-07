# Residual LP (notes section 12): for a closure space (F, cl) on [k] (closed family F containing
# 0, all singletons, FULL), decide whether "Frankl fails" is LP-infeasible over ALL lattices whose
# Max-J closure is F.  Variables:
#   f(C) >= 1 (C in F), f(FULL) = 1                      fibre sizes
#   x(D,C) >= 0, C in F \ {0, FULL}, D in F, D subset C & cl(C^c), D compatible with C
#                                                        non-skeleton a with B(a)=C whose residual
#                                                        rho(a) has B = D
# Constraints (all valid for every lattice, see notes section 12):
#   (L)  f(C) - 1 = sum_D x(D,C)
#   (H)  for every Z in F, Z subset C, and every D0:  with I(D) = [cl(Z|D), C & cl(Z|C^c)] cap F,
#        sum_{D : I(D) subset I(D0)} x(D,C) <= sum_{Y in I(D0), Y != C} (f(Y) - 1) + [C in I(D0)] * BIG
#        (elements m_Z v b are distinct for distinct b serving C, non-skeleton, B in I(D))
#   (B)  Lemma 2.13 injections (as in counterexample_search/frankl_lp.py)
#   (F)  Frankl fails: 2 sum_{C ni i} f(C) - sum_C f(C) >= 1 for every i
#   (P)  optional pair-count cuts for residuals serving several positive closed sets (notes 12.5)
# Output: infeasible => Frankl holds for every lattice with this Max-J closure (LP certificate;
# the dual multipliers of (F) are the weights lambda).
import sys, numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix

def closure_fn(F, FULL):
    Fs = sorted(F)
    def cl(S):
        c = FULL
        for T in Fs:
            if T & S == S: c &= T
        return c
    return cl

def build_lp(F, k, use_resid=True, use_beta=True, use_pairs=False, qmax=None):
    FULL = (1 << k) - 1
    F = sorted(set(F)); cl = closure_fn(F, FULL); Fset = set(F)
    fi = {C: i for i, C in enumerate(F)}; nv = len(F)
    X = {}
    if use_resid:
        for C in F:
            if C in (0, FULL): continue
            U0 = C & cl(FULL & ~C)
            for D in F:
                if D & U0 != D: continue
                # compatibility: for every closed Z subset C: cl(Z|D) subset C & cl(Z|C^c)
                ok = True
                for Z in F:
                    if Z & C == Z and cl(Z | D) & ~(C & cl(Z | (FULL & ~C))): ok = False; break
                if ok: X[(D, C)] = nv; nv += 1
    rows = []; rhs = []; eqrows = []; eqrhs = []
    def row(): return {}
    # (L)
    if use_resid:
        for C in F:
            if C in (0, FULL): continue
            r = {fi[C]: 1.0}
            for (D, C2), j in X.items():
                if C2 == C: r[j] = r.get(j, 0) - 1
            eqrows.append(r); eqrhs.append(1.0)
        # (H)
        byC = {}
        for (D, C), j in X.items(): byC.setdefault(C, []).append(D)
        for C, Ds in byC.items():
            Cc = FULL & ~C
            for Z in F:
                if Z & C != Z or Z == C: continue
                top = C & cl(Z | Cc)
                I = {D: frozenset(Y for Y in F if Y & top == Y and Y & cl(Z | D) == cl(Z | D)) for D in Ds}
                for D0 in Ds:
                    I0 = I[D0]
                    if C in I0: continue
                    r = {}
                    for D in Ds:
                        if I[D] <= I0: r[X[(D, C)]] = r.get(X[(D, C)], 0) + 1
                    const = 0.0
                    for Y in I0:
                        r[fi[Y]] = r.get(fi[Y], 0) - 1; const += 1
                    rows.append(r); rhs.append(-const)
    # (P) pair-count cuts (notes 12.5): residuals serving several closed sets at once.
    #   For residual level D: T_D = sum_C x(D,C);  Q_D = sum_{b at level D} p_b(p_b - 1) where p_b = #sets b serves.
    #   Q_D >= 2q T_D - q(q+1)(f(D) - 1)                       (secant cuts, integer q >= 1)
    #   Q_D <= sum_{C, Z} M_D(C,Z) u(D,C,Z),  u(D,C,Z) <= x(D,C),  sum_D u(D,C,Z) <= f(Z) - 1
    #   (C, C' range over the positive closed sets K only: T_D, Q_D, p_b are counted inside K)
#   M_D(C,Z) = #{C' in K, C' != C : C & C' = Z, (D,C') compatible, cl(C'^c) not subset C, cl(C^c) not subset C'}
    if use_resid and use_pairs:
        ccl = {C: cl(FULL & ~C) for C in F}
        Dlev = sorted(set(D for (D, C) in X))
        byD = {}
        for (D, C), j in X.items(): byD.setdefault(D, []).append(C)
        Uv = {}
        for D in Dlev:
            # pairs are counted inside the class K of positive closed sets (w(C) = 2|C| - k > 0); any class is valid
            Cs = [C for C in byD[D] if 2 * bin(C).count('1') > k]
            if not Cs: continue
            Mtab = {}
            for C in Cs:
                for C2 in Cs:
                    if C2 == C or ccl[C2] & ~C == 0 or ccl[C] & ~C2 == 0: continue
                    Z = C & C2
                    Mtab[(C, Z)] = Mtab.get((C, Z), 0) + 1
            if not Mtab: continue
            Qj = nv; nv += 1
            Pr = {}
            for (C, Z), m in Mtab.items():
                j = nv; nv += 1; Uv[(D, C, Z)] = j
                rows.append({j: 1.0, X[(D, C)]: -1.0}); rhs.append(0.0)
                Pr[j] = Pr.get(j, 0) - m
            Pr[Qj] = 1.0; rows.append(Pr); rhs.append(0.0)          # Q_D - sum M u <= 0
            T = {X[(D, C)]: 1.0 for C in Cs}   # T_D restricted to K
            qm = qmax if qmax is not None else len(Cs)
            for q in range(1, qm + 1):                                # 2q T - q(q+1)(f(D)-1) - Q <= 0
                r = {j: 2.0 * q for j in T}; r[fi[D]] = r.get(fi[D], 0) - q * (q + 1); r[Qj] = -1.0
                rows.append(r); rhs.append(-q * (q + 1))
        byCZ = {}
        for (D, C, Z), j in Uv.items(): byCZ.setdefault((C, Z), []).append(j)
        for (C, Z), js in byCZ.items():                               # sum_D u(D,C,Z) - f(Z) <= -1
            r = {j: 1.0 for j in js}; r[fi[Z]] = r.get(fi[Z], 0) - 1.0
            rows.append(r); rhs.append(-1.0)
    # (B) Lemma 2.13
    if use_beta:
        for C in F:
            if C in (0, FULL): continue
            Z = cl(FULL & ~C)
            for Y in F:
                if (Y & Z) != Y or (C & Z) & ~Y: continue
                r = {}
                for C1 in F:
                    if C1 & C == C and (C1 & Z) & ~Y == 0: r[fi[C1]] = r.get(fi[C1], 0) + 1
                for C2 in F:
                    if C2 & Y == C2: r[fi[C2]] = r.get(fi[C2], 0) - 1
                rows.append(r); rhs.append(0.0)
    # (F) Frankl failure: -(2 sum_{C ni i} f - sum f) <= -1
    frows = []
    for i in range(k):
        r = {}
        for C in F: r[fi[C]] = -((2 if C >> i & 1 else 0) - 1)
        rows.append(r); rhs.append(-1.0); frows.append(len(rows) - 1)
    bounds = [(1, None)] * len(F) + [(0, None)] * (nv - len(F))
    bounds[fi[FULL]] = (1, 1)
    return dict(F=F, k=k, FULL=FULL, nv=nv, rows=rows, rhs=rhs, eqrows=eqrows, eqrhs=eqrhs,
                frows=frows, bounds=bounds, fi=fi, X=X)

def _mat(rs, nv):
    A = lil_matrix((len(rs), nv))
    for t, r in enumerate(rs):
        for j, v in r.items(): A[t, j] = v
    return A.tocsr()

def residual_lp(F, k, use_resid=True, use_beta=True, maxt=False, use_pairs=False, qmax=None):
    """True iff 'Frankl fails' is infeasible (maxt=True: return the max margin t, t<=0 means proved)."""
    P = build_lp(F, k, use_resid, use_beta, use_pairs, qmax)
    nv, rows, rhs, eqrows, eqrhs, bounds = P['nv'], [dict(r) for r in P['rows']], list(P['rhs']), P['eqrows'], P['eqrhs'], P['bounds']
    if maxt:   # maximise t with 2 sum_{C ni i} f - sum f >= t, t <= 1 (Frankl-failure margin); t <= 0 <=> proved
        for t_ in P['frows']: rows[t_][nv] = 1.0; rhs[t_] = 0.0
        c = np.zeros(nv + 1); c[nv] = -1
        res = linprog(c, A_ub=_mat(rows, nv + 1), b_ub=np.array(rhs), A_eq=_mat(eqrows, nv + 1) if eqrows else None,
                      b_eq=np.array(eqrhs) if eqrows else None, bounds=bounds + [(None, 1)], method="highs")
        return -res.fun if res.status == 0 else None
    res = linprog(np.zeros(nv), A_ub=_mat(rows, nv), b_ub=np.array(rhs),
                  A_eq=_mat(eqrows, nv) if eqrows else None, b_eq=np.array(eqrhs) if eqrows else None,
                  bounds=bounds, method="highs")
    return res.status == 2

def certificate(F, k, eps=None, den=10**9, use_resid=True, use_beta=True, use_pairs=False, qmax=None):
    """Tries eps = 1e-6, then 0, then 1e-8 (the eps-bonus LP can be unbounded); see _certificate."""
    for e in ([eps] if eps is not None else [1e-6, 0.0, 1e-8]):
        c = _certificate(F, k, e, den, use_resid, use_beta, use_pairs, qmax)
        if c is not None and c[0] < 1: return c
    return c

def _certificate(F, k, eps, den, use_resid, use_beta, use_pairs, qmax):
    """Exact Farkas certificate.  Solves max t + eps*sum(v) (pushes dual slack), rounds the dual
    multipliers lambda (on the Frankl rows) and mu (on the other inequality rows) to rationals,
    recomputes the free multipliers nu of the (L) equalities exactly, and checks in exact arithmetic:
        g(v) = lambda.ex(v) - sum mu_r (A_r v - b_r) + sum nu_C (L_C(v) - 1)
    has coefficient <= 0 on every variable with a lower bound only, so that
        lambda.ex(v) <= g(v) <= G := g evaluated at the lower bounds   for every feasible v.
    Returns (G, lambda) with lambda a dict i -> Fraction summing to 1, or None.
    G < 1 proves: every lattice with this Max-J closure has some i with 2|up m_i| - n <= 0."""
    from fractions import Fraction as Fr
    P = build_lp(F, k, use_resid, use_beta, use_pairs, qmax)
    nv, rows, rhs, eqrows, eqrhs, bounds = P['nv'], [dict(r) for r in P['rows']], list(P['rhs']), P['eqrows'], P['eqrhs'], P['bounds']
    frows = set(P['frows'])
    for t_ in frows: rows[t_][nv] = 1.0; rhs[t_] = 0.0
    c = np.full(nv + 1, -eps); c[nv] = -1
    res = linprog(c, A_ub=_mat(rows, nv + 1), b_ub=np.array(rhs), A_eq=_mat(eqrows, nv + 1) if eqrows else None,
                  b_eq=np.array(eqrhs) if eqrows else None, bounds=bounds + [(None, 1)], method="highs")
    if res.status != 0: return None
    mult = [max(Fr(0), Fr(float(-m)).limit_denominator(den)) for m in res.ineqlin.marginals]
    orig = P['rows']; orhs = P['rhs']
    lam = {i: mult[t_] for i, t_ in enumerate(P['frows'])}
    s = sum(lam.values())
    if s == 0: return None
    lam = {i: v / s for i, v in lam.items()}
    mult = [m / s for m in mult]
    coef = [Fr(0)] * nv; c0 = Fr(0)
    Fl = P['F']
    for i in range(k):            # lambda . ex(v)
        for C in Fl:
            coef[P['fi'][C]] += lam[i] * ((2 if C >> i & 1 else 0) - 1)
    for t_, r in enumerate(orig):  # - mu_r (A_r v - b_r)
        if t_ in frows or mult[t_] == 0: continue
        for j, v in r.items(): coef[j] -= mult[t_] * Fr(v)
        c0 += mult[t_] * Fr(orhs[t_])
    for r in eqrows:               # + nu_C (f(C) - sum_D x(D,C) - 1), nu_C chosen optimally
        fC = [j for j, v in r.items() if v > 0][0]; xs = [j for j, v in r.items() if v < 0]
        nu = max([coef[j] for j in xs], default=-coef[fC])
        coef[fC] += nu; c0 -= nu
        for j in xs: coef[j] -= nu
    G = c0
    for j in range(nv):
        lo, hi = bounds[j]
        if hi is not None and lo == hi: G += coef[j] * lo; continue
        if coef[j] > 0: return None
        G += coef[j] * lo
    return G, lam

def closed_family(k, gens):
    FULL = (1 << k) - 1; F = {0, FULL} | {1 << i for i in range(k)} | set(gens)
    ch = True
    while ch:
        ch = False
        for a in list(F):
            for b in list(F):
                if a & b not in F: F.add(a & b); ch = True
    return sorted(F)

if __name__ == "__main__":
    from itertools import combinations
    def uniform(r, k): return [S for S in range(1 << k) if bin(S).count('1') <= r - 1] + [(1 << k) - 1]
    def pstar(k):
        F = {0, (1 << k) - 1} | {1 << i for i in range(k)}
        for rr in range(1, k - 1):
            for S in combinations(range(1, k), rr - 1): F.add(1 | sum(1 << s for s in S))
        return sorted(F)
    tests = [("U57", uniform(5, 7), 7), ("U68", uniform(6, 8), 8), ("U69", uniform(6, 9), 9), ("U79", uniform(7, 9), 9),
             ("pstar7", pstar(7), 7), ("pstar8", pstar(8), 8)]
    for name, F, k in tests:
        old = residual_lp(F, k, use_resid=False)
        new = residual_lp(F, k, use_resid=True)
        print(f"{name}: |F|={len(F)}  old fibre LP proves Frankl: {old}   residual LP proves Frankl: {new}", flush=True)

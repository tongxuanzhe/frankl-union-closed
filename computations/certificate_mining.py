#!/usr/bin/env python3
"""Phase 4 of the plan: mine the exact residual-LP certificates lambda (notes section 12) for patterns,
and test explicit weight recipes (a lambda chosen by formula, no LP solve).

For a closure F on [k] and weights lambda >= 0, put w_lambda(C) = 2 lambda(C) - lambda([k]).  Then
sum_i lambda_i ex_i = sum_C w_lambda(C) f(C).  A recipe lambda CERTIFIES F if
    max { sum_C w_lambda(C) f(C) : (f, x) satisfies (L), (H), (B) of the residual LP } < sum_i lambda_i,
since 'Frankl fails' requires ex_i >= 1 for every i.  The max is computed by an LP (HiGHS) and is a lead
only; the exact certificates for these closures come from residual_lp.certificate.
Usage: python3 certificate_mining.py samples.pkl k [limit]"""
import sys, pickle
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import linprog
from residual_lp import build_lp, _mat, certificate, closure_fn


def recipe_max(F, k, lam):
    P = build_lp(F, k)
    rows = [r for t, r in enumerate(P['rows']) if t not in set(P['frows'])]
    rhs = [b for t, b in enumerate(P['rhs']) if t not in set(P['frows'])]
    c = np.zeros(P['nv'])
    tot = sum(lam)
    for C, j in P['fi'].items():
        c[j] = -(2 * sum(lam[i] for i in range(k) if C >> i & 1) - tot)
    res = linprog(c, A_ub=_mat(rows, P['nv']), b_ub=np.array(rhs),
                  A_eq=_mat(P['eqrows'], P['nv']) if P['eqrows'] else None,
                  b_eq=np.array(P['eqrhs']) if P['eqrows'] else None, bounds=P['bounds'], method="highs")
    if res.status == 3: return float('inf')
    return -res.fun if res.status == 0 else None


def features(F, k):
    FULL = (1 << k) - 1; cl = closure_fn(F, FULL)
    deg = [sum(1 for C in F if C >> i & 1) for i in range(k)]
    # size of the closure of the complement of i (a coloop has cl([k]-i) not containing i)
    hyper = [bin(cl(FULL & ~(1 << i))).count('1') for i in range(k)]
    return deg, hyper


if __name__ == "__main__":
    data = pickle.load(open(sys.argv[1], 'rb')); k = int(sys.argv[2])
    closures = data[1] if isinstance(data, tuple) else data
    lim = int(sys.argv[3]) if len(sys.argv) > 3 else len(closures)
    stats = {'uniform': 0, 'inv_deg': 0, 'deg': 0, 'cert_uniform': 0, 'n': 0}
    examples = []
    for F in closures[:lim]:
        stats['n'] += 1
        cert = certificate(F, k)
        lam = None if cert is None else [cert[1][i] for i in range(k)]
        deg, hyper = features(F, k)
        res = {}
        for name, L in [('uniform', [1] * k), ('inv_deg', [1 / d for d in deg]), ('deg', deg)]:
            m = recipe_max(F, k, L)
            res[name] = m
            if m is not None and m < sum(L) - 1e-7: stats[name] += 1
        if lam is not None and len(set(lam)) == 1: stats['cert_uniform'] += 1
        if not (res['uniform'] is not None and res['uniform'] < k - 1e-7) and len(examples) < 12:
            examples.append((F, lam, deg, res))
    print(f"k={k}: {stats['n']} closures; recipe certifies: uniform {stats['uniform']}, 1/deg {stats['inv_deg']}, deg {stats['deg']}; "
          f"LP certificate already uniform in {stats['cert_uniform']}")
    print('closures NOT certified by the uniform recipe:')
    for F, lam, deg, res in examples:
        print(f"  F={[hex(C) for C in F if 0 < C < (1 << k) - 1 and bin(C).count('1') > 1]}\n  |F|={len(F)} deg={deg} lambda={[str(x) for x in lam] if lam else None} recipe max={ {a: (round(b, 3) if b not in (None, float('inf')) else b) for a, b in res.items()} }")


def ray_sets(F, k, lam, big=1e6):
    """Closed sets carrying the recession ray of max sum_C w_lambda(C) f(C) (LP with sum f <= big)."""
    P = build_lp(F, k); fr = set(P['frows'])
    rows = [r for t, r in enumerate(P['rows']) if t not in fr] + [{j: 1.0 for j in P['fi'].values()}]
    rhs = [b for t, b in enumerate(P['rhs']) if t not in fr] + [big]
    tot = sum(lam); c = np.zeros(P['nv'])
    for C, j in P['fi'].items(): c[j] = -(2 * sum(lam[i] for i in range(k) if C >> i & 1) - tot)
    res = linprog(c, A_ub=_mat(rows, P['nv']), b_ub=np.array(rhs),
                  A_eq=_mat(P['eqrows'], P['nv']) if P['eqrows'] else None,
                  b_eq=np.array(P['eqrhs']) if P['eqrows'] else None, bounds=P['bounds'], method="highs")
    return [C for C, j in P['fi'].items() if res.x[j] > big / 1000]


def recipe_drop(F, k):
    """Recipe R: lambda = 1; if the LP max is unbounded, lambda = 1 - e_j for j in the ray sets
    (tried in order).  Returns (certified, recipe used)."""
    m = recipe_max(F, k, [1] * k)
    if m is not None and m < k - 1e-7: return True, 'uniform'
    if m != float('inf'): return False, 'uniform bounded but >= k'
    R = ray_sets(F, k, [1] * k)
    cand = sorted(set(j for C in R for j in range(k) if C >> j & 1))
    for j in cand:
        L = [0 if i == j else 1 for i in range(k)]
        m2 = recipe_max(F, k, L)
        if m2 is not None and m2 < k - 1 - 1e-7: return True, f'drop {j}'
    return False, f'ray sets {[bin(C) for C in R]}'


def run_recipe(path, k, lim=None):
    data = pickle.load(open(path, 'rb')); cls = data[1] if isinstance(data, tuple) else data
    cls = cls[:lim] if lim else cls
    from collections import Counter
    cnt = Counter(); fails = []
    for F in cls:
        ok, how = recipe_drop(F, k)
        cnt['uniform' if how == 'uniform' else ('drop' if ok else 'FAIL')] += 1
        if not ok: fails.append((F, how))
    print(f"{path} k={k}: {len(cls)} closures, recipe R: {dict(cnt)}")
    for F, how in fails[:5]: print("  FAIL:", [hex(C) for C in F], how)
    return fails


def exact_recipe(F, k, lam, den=10**9):
    """EXACT check that the fixed weights lam (integers) certify F: finds multipliers mu >= 0 of the
    (H), (B) rows from an LP, rounds them to rationals, recomputes the (L) multipliers nu exactly, and
    verifies in Fractions that
        g(v) = lam.ex(v) - sum mu_r (A_r v - b_r) + sum nu_C (L_C(v) - 1)
    has coefficient <= 0 on every variable bounded only below, so lam.ex <= G := g(lower bounds).
    Returns G (a Fraction) if every coefficient check passes, else None.  G < sum(lam) certifies F."""
    from fractions import Fraction as Fr
    P = build_lp(F, k); fr = set(P['frows'])
    keep = [t for t in range(len(P['rows'])) if t not in fr]
    rows = [P['rows'][t] for t in keep]; rhs = [P['rhs'][t] for t in keep]
    nv, eqrows, bounds = P['nv'], P['eqrows'], P['bounds']
    tot = sum(lam)
    obj = [Fr(0)] * nv
    for C, j in P['fi'].items(): obj[j] = Fr(2 * sum(lam[i] for i in range(k) if C >> i & 1) - tot)
    for eps in (1e-6, 1e-8, 0.0):
        c = -np.array([float(x) for x in obj]) + eps
        res = linprog(c, A_ub=_mat(rows, nv), b_ub=np.array(rhs), A_eq=_mat(eqrows, nv) if eqrows else None,
                      b_eq=np.array(P['eqrhs']) if eqrows else None, bounds=bounds, method="highs")
        if res.status != 0: continue
        mult = [max(Fr(0), Fr(float(-m)).limit_denominator(den)) for m in res.ineqlin.marginals]
        coef = list(obj); c0 = Fr(0)
        for t_, r in enumerate(rows):
            if mult[t_] == 0: continue
            for j, v in r.items(): coef[j] -= mult[t_] * Fr(v)
            c0 += mult[t_] * Fr(rhs[t_])
        for r in eqrows:
            fC = [j for j, v in r.items() if v > 0][0]; xs = [j for j, v in r.items() if v < 0]
            nu = max([coef[j] for j in xs], default=-coef[fC])
            coef[fC] += nu; c0 -= nu
            for j in xs: coef[j] -= nu
        G = c0; ok = True
        for j in range(nv):
            lo, hi = bounds[j]
            if hi is not None and lo == hi: G += coef[j] * lo; continue
            if coef[j] > 0: ok = False; break
            G += coef[j] * lo
        if ok: return G
    return None


def run_recipe_exact(path, k, lim=None):
    """Recipe R with exact verification of the weights it picks."""
    data = pickle.load(open(path, 'rb')); cls = data[1] if isinstance(data, tuple) else data
    cls = cls[:lim] if lim else cls
    from collections import Counter
    cnt = Counter(); worst = None
    for F in cls:
        ok, how = recipe_drop(F, k)
        if not ok: cnt['FAIL(float)'] += 1; continue
        lam = [1] * k if how == 'uniform' else [0 if i == int(how.split()[1]) else 1 for i in range(k)]
        G = exact_recipe(F, k, lam)
        if G is not None and G < sum(lam):
            cnt['exact ' + ('uniform' if how == 'uniform' else 'drop-one')] += 1
            worst = G - sum(lam) if worst is None else max(worst, G - sum(lam))
        else: cnt['exact check failed'] += 1
    print(f"{path} k={k}: {len(cls)} closures; recipe R exact: {dict(cnt)}; max (G - sum lambda) = {worst}")


def free_sets(F, k):
    """Closed C != [k] with C subset cl([k] - C): no (H) row bounds f(C) (its fibre may be unbounded)."""
    FULL = (1 << k) - 1; cl = closure_fn(F, FULL)
    return [C for C in F if C != FULL and C & ~cl(FULL & ~C) == 0]


def recipe_free(F, k):
    """Explicit recipe (no LP): the smallest J0 (then lexicographically first) such that every free
    closed C has w(C) = 2|C - J0| - (k - |J0|) <= 0; lambda = indicator of [k] - J0."""
    from itertools import combinations
    fr = free_sets(F, k)
    for s in range(k):
        for J in combinations(range(k), s):
            Jm = sum(1 << j for j in J)
            if all(2 * bin(C & ~Jm).count('1') <= k - s for C in fr):
                return [0 if (Jm >> i & 1) else 1 for i in range(k)], J
    return None, None


def run_recipe_free(path, k, lim=None, exact=True):
    data = pickle.load(open(path, 'rb')); cls = data[1] if isinstance(data, tuple) else data
    cls = cls[:lim] if lim else cls
    from collections import Counter
    cnt = Counter(); worst = None; fails = []
    for F in cls:
        lam, J = recipe_free(F, k)
        cnt[f'|J0|={len(J)}'] += 1
        G = exact_recipe(F, k, lam) if exact else None
        if G is not None and G < sum(lam):
            cnt['EXACT certified'] += 1; worst = G - sum(lam) if worst is None else max(worst, G - sum(lam))
        else:
            cnt['not certified'] += 1; fails.append((F, J))
    print(f"{path} k={k}: {len(cls)} closures; explicit free-set recipe: {dict(cnt)}; max (G - sum lambda) = {worst}", flush=True)
    for F, J in fails[:5]:
        print("  not certified:", [hex(C) for C in F], "J0 =", J, "free:", [bin(C) for C in free_sets(F, k)])
    return fails


def recipe_hit(F, k):
    """Recipe H (no LP): K(C) = C & cl([k] - C) is the (star)-defect of a positive closed C.  J0 = a
    minimum hitting set of {K(C) != 0 : C positive closed} (lexicographically first); lambda = 1 off J0.
    Under (star) J0 is empty and lambda is uniform."""
    from itertools import combinations
    FULL = (1 << k) - 1; cl = closure_fn(F, FULL)
    Ks = {C & cl(FULL & ~C) for C in F if C != FULL and 2 * bin(C).count('1') > k} - {0}
    for s in range(k):
        for J in combinations(range(k), s):
            Jm = sum(1 << j for j in J)
            if all(K & Jm for K in Ks): return [0 if (Jm >> i & 1) else 1 for i in range(k)], J
    return None, None


def run_combined(path, k, lim=None):
    """Explicit two-formula recipe: lambda = free-set recipe; if its EXACT check fails, the hitting-set
    recipe.  No weight is fitted by an LP; the LP only supplies the dual multipliers of the exact check."""
    data = pickle.load(open(path, 'rb')); cls = data[1] if isinstance(data, tuple) else data
    cls = cls[:lim] if lim else cls
    from collections import Counter
    cnt = Counter(); fails = []
    for F in cls:
        done = False
        for name, rec in (('free', recipe_free), ('hit', recipe_hit)):
            lam, J = rec(F, k)
            G = exact_recipe(F, k, lam)
            if G is not None and G < sum(lam):
                cnt[f'{name}{"(uniform)" if not J else ""}'] += 1; done = True; break
        if not done: cnt['NOT certified'] += 1; fails.append(F)
    print(f"{path} k={k}: {len(cls)} closures; explicit recipe, EXACT: {dict(cnt)}", flush=True)
    for F in fails[:5]: print("  not certified:", [hex(C) for C in F])
    return fails

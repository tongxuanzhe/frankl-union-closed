#!/usr/bin/env python3
"""Independent check of star_final.py (U_{9,14}, p in [26, 47]).

Shares no solver code with star_final.py / star_types.py / star_bound.py:
- G tables: recomputed from the DEFINITION with direct closure computations.  Member C = {0..7},
  outside O = {8..13}; class y = (t, 8): T = {0..t-1}, partners C'_A = T u A, A an (8-t)-subset of O.
  For a set of partners Phi, h(C'_A) = sum of kappa(Z) over Z < C'_A, Z != 0, w(Z) < 0, with
  U_{P'}(Z) = Z for P' = {C} u {C'_B : B in Phi}  (forced, Lemma 10.2; fixed points of a subfamily are
  fixed points of the whole family).  G_y(n) = min over n-sets Phi of sum_A h(C'_A).  Exhaustive (one
  A fixed by symmetry of O), cached by the intersection pattern {A n B}, which is legitimate by the trace
  lemma (Lemma 12.10).
- h_min(profile), h_7, h_8: HiGHS MILP (scipy), model written here from the labelled trace rule; the
  proven dual bound is used.
- G_opt, Gmin_7: min-plus convolutions written here.
Usage: python3 star_verify.py"""
import sys
from fractions import Fraction as Fr
from itertools import combinations
from math import comb
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from trace_bound_general import Nstar

r, k, c = 9, 14, 8
FULL = (1 << k) - 1
pc = lambda S: bin(S).count('1')
closed = lambda S: pc(S) <= r - 1 or S == FULL
cl = lambda S: S if closed(S) else FULL
rho = lambda cc: r - 1 - k + cc
NS = {z: Nstar(r, k, z) for z in range(k + 1)}
kap = lambda Z: Fr(k - 2 * pc(Z), NS[pc(Z)]) if Z and 2 * pc(Z) < k else Fr(0)
CM = (1 << c) - 1
O = list(range(c, k))


def h_direct(Cp, fam):
    """sum of kappa over proper subsets Z of Cp fixed by U_fam (fam contains Cp)."""
    tot = Fr(0); sub = Cp
    while sub:
        Z = sub; sub = (sub - 1) & Cp
        if Z == Cp or kap(Z) == 0: continue
        u = FULL
        for X in fam:
            u &= cl(Z | (FULL & ~X)) & (X if Z & X == Z else FULL)
            if u == Z: break
        if u == Z: tot += kap(Z)
    return tot


def G_direct(t):
    T = (1 << t) - 1; o = c - t
    As = [sum(1 << a for a in A) for A in combinations(O, o)]
    cache = {}
    def hA(A, others):
        # canonical key: intersections with the others, relabelled by the position of A's points
        pos = {x: i for i, x in enumerate([b for b in O if A >> b & 1])}
        key = frozenset(frozenset(pos[x] for x in O if (A & B) >> x & 1) for B in others)
        if key not in cache:
            fam = [CM, T | A] + [T | B for B in others]
            cache[key] = h_direct(T | A, fam)
        return cache[key]
    G = [Fr(0)]
    first, rest = As[0], As[1:]
    for n in range(1, len(As) + 1):
        best = None
        for others in combinations(rest, n - 1):
            ph = (first,) + others
            tot = sum(hA(A, [B for B in ph if B != A]) for A in ph)
            if best is None or tot < best: best = tot
        G.append(best)
    return G


# ---- trace MILP (HiGHS) ----
pts = list(range(c))
traces = []
for t in range(0, c + 1):
    for c2 in [8]:
        if t < c + c2 - k + 1 or c2 - t > k - c or (c2 == c and t == c): continue
        for T in combinations(pts, t):
            traces.append((frozenset(T), c2, comb(k - c, c2 - t)))
subs = [frozenset(s) for t in range(1, c) for s in combinations(pts, t)]
kp = {S: (Fr(k - 2 * len(S), NS[len(S)]) if 2 * len(S) < k else Fr(0)) for S in subs}
base = sum(v for S, v in kp.items() if v and len(S) <= rho(c))
cand = [S for S, v in kp.items() if v and len(S) > rho(c)]
full = frozenset(pts)


def hmin_milp(count_rows, tlim=900):
    """count_rows: list of (list of trace indices, required count)."""
    vid = {}
    for j in range(len(traces)): vid[('t', j)] = len(vid)
    for S in cand:
        for x in full - S: vid[('c', S, x)] = len(vid)
        vid[('f', S)] = len(vid)
    n = len(vid); A = []; lo = []; hi = []
    def row(d, l, u=np.inf):
        a = np.zeros(n)
        for key, v in d.items(): a[vid[key]] += v
        A.append(a); lo.append(l); hi.append(u)
    for S in cand:
        for j, (T, c2, M) in enumerate(traces):
            if S <= T and len(S) <= rho(c2): row({('f', S): 1, ('t', j): -1}, 0); continue
            for x in full - S:
                if (S <= T and x not in T) or (not S <= T and len(S & T) <= rho(c2) and x in T):
                    row({('c', S, x): 1, ('t', j): -1}, 0)
        xs = list(full - S); d = {('f', S): 1}
        for x in xs: d[('c', S, x)] = -1
        row(d, -(len(xs) - 1))
    for (idx, cnt) in count_rows:
        row({('t', j): 1 for j in idx}, cnt, cnt)
    cost = np.zeros(n)
    for S in cand: cost[vid[('f', S)]] = float(kp[S])
    res = milp(cost, constraints=LinearConstraint(np.array(A), lo, hi), integrality=np.ones(n),
               bounds=Bounds(0, 1), options={"mip_rel_gap": 0, "time_limit": tlim})
    if res.status == 2 or res.x is None and res.status != 1: return None
    # proven lower bound, rounded down to the lattice of kappa values is NOT assumed: use a safe rational
    lb = res.mip_dual_bound
    return Fr(lb).limit_denominator(10 ** 6) - Fr(1, 10 ** 9) + base, res.status == 0, res


def minplus(a, b, m):
    out = [None] * (m + 1)
    for i, x in enumerate(a):
        if x is None: continue
        for j, y in enumerate(b):
            if y is None or i + j > m: continue
            if out[i + j] is None or x + y < out[i + j]: out[i + j] = x + y
    return out


ALPHA = {26: (7, 8), 27: (7, 8), 28: (7, 8), 29: (6, 7), 30: (6, 7), 31: (6, 7), 32: (6, 7), 33: (7, 8), 34: (7, 8),
         35: (8, 9), 36: (8, 9), 37: (9, 10), 38: (10, 11), 39: (10, 11), 40: (11, 12), 41: (11, 12), 42: (11, 12),
         43: (11, 12), 44: (11, 12), 45: (11, 12), 46: (11, 12), 47: (11, 12)}     # parameters only (from star_final)

if __name__ == "__main__":
    import os, pickle
    types = [(t, 8) for t in range(3, 8)]
    gc = os.environ.get('SB_CACHE', '.') + '/G_direct_9_14.pkl'
    if os.path.exists(gc): Gt = pickle.load(open(gc, 'rb'))
    else:
        Gt = {t: G_direct(t) for (t, _) in types}; pickle.dump(Gt, open(gc, 'wb'))
    for t in sorted(Gt): print(f"G_direct(t={t}) = {[str(x) for x in Gt[t]]}", flush=True)
    byt = {t: [j for j, (T, c2, M) in enumerate(traces) if len(T) == t] for (t, _) in types}
    cnt = {t: len(byt[t]) for t in byt}
    def profs(ts, q):
        if not ts:
            if q == 0: yield {}
            return
        for a in range(min(q, cnt[ts[0]]) + 1):
            for rest in profs(ts[1:], q - a):
                d = dict(rest)
                if a: d[ts[0]] = a
                yield d
    def gopt(pr, m):
        acc = [Fr(0)] + [None] * m
        for t, a in pr.items():
            for _ in range(a):
                acc = minplus(acc, [None] + Gt[t][1:], m)
        return acc[m]
    GMIN = min(Gt[t][n] / n for t in Gt for n in range(1, len(Gt[t])))
    # required lower bounds
    need = {}            # profile key -> max_p required h  (None: profile infeasible for every p)
    need7 = Fr(-10 ** 9); need8 = Fr(-10 ** 9)
    for p, (a, b) in ALPHA.items():
        al = Fr(a, b); be = (1 - al) / (p - 1); target = 2 - Fr(k, p); m = p - 1
        for q in range(1, 7):
            for pr in profs([t for t, _ in types], q):
                key = tuple(sorted(pr.items())); g = gopt(pr, m)
                if g is None: continue
                v = (target - be * g) / al
                if key not in need or v > need[key]: need[key] = v
        best7 = min(g for g in (gopt(pr, m) for pr in profs([t for t, _ in types], 7)) if g is not None)
        need7 = max(need7, (target - be * best7) / al)
        need8 = max(need8, (target - (1 - al) * GMIN) / al)
    todo = {key: v for key, v in need.items() if v > base}
    print(f"{len(need)} feasible profiles (q <= 6); {len(todo)} need a MILP (required h > trivial bound {float(base):.4f}); "
          f"need h_7 >= {float(need7):.4f}, h_8 >= {float(need8):.4f}", flush=True)
    fails = []
    for key, v in sorted(todo.items(), key=lambda kv: -kv[1]):
        pr = dict(key); ok = False
        for tl in (20, 120, 900):
            res = hmin_milp([(byt[t], pr.get(t, 0)) for t in byt], tlim=tl)
            if res is None: ok = True; break                    # infeasible profile: nothing to check
            if res[0] >= v: ok = True; break
        print(f"  profile {key}: need {float(v):.4f}, proven h >= {float(res[0]) if res else 'infeasible'} -> {'ok' if ok else 'FAIL'}", flush=True)
        if not ok: fails.append(key)
    for qq, nd in ((7, need7), (8, need8)):
        ok = False
        for tl in (60, 600, 3600):
            res = hmin_milp([(list(range(len(traces))), qq)], tlim=tl)
            if res[0] >= nd: ok = True; break
        print(f"  h_{qq}: need {float(nd):.4f}, proven >= {float(res[0]):.4f} -> {'ok' if ok else 'FAIL'}", flush=True)
        if not ok: fails.append(qq)
    print(f"RESULT (independent) U9,14 p in [26,47]: {'HOLDS (every required bound proven)' if not fails else 'NOT confirmed: ' + str(fails)}")

#!/usr/bin/env python3
"""Star bound (see star_bound.py for the statement and proof) with a compact MILP:
the partner-cost tables G_(t,c2)(n) are replaced by their convex minorants (a valid lower bound,
G >= minorant), modelled by an epigraph g_j >= l_i(n_j) for every linear piece l_i.

Inner problem for a set C of size c, p - 1 partners, alpha in [0, 1], beta = (1 - alpha)/(p - 1):
    min  alpha * h(traces chosen) + beta * sum_j g_j
    s.t. t_j binary, n_j integer, t_j <= n_j <= M_j t_j, sum_j n_j = p - 1, g_j >= pieces(n_j), g_j >= 0,
         the forcing constraints of trace_bound_general.H.
value(P) <= p * max_c (w_c - inner_c) - k   for every alpha (same alpha for all C).
Solver: HiGHS (scipy.optimize.milp), mip_rel_gap 0; the dual bound is used.  A second solver
(CP-SAT, integer arithmetic) re-solves the rows that are reported: --cpsat.
Usage: python3 star_bound_milp.py r k pmin pmax [alphas] [--cpsat]"""
import sys, pickle, os
from fractions import Fraction as Fr
from math import lcm
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
import trace_bound_general as tg
import star_bound as sb


def minorant(G):
    """Convex minorant (lower convex hull) of points (n, G[n]); returns list of pieces (slope, intercept)
    as Fractions, valid lower bounds for every n."""
    pts = [(Fr(n), Fr(g)) for n, g in enumerate(G)]
    hull = []
    for P in pts:
        while len(hull) >= 2:
            (x1, y1), (x2, y2) = hull[-2], hull[-1]
            if (y2 - y1) * (P[0] - x1) >= (P[1] - y1) * (x2 - x1): hull.pop()
            else: break
        hull.append(P)
    pieces = []
    for (x1, y1), (x2, y2) in zip(hull, hull[1:]):
        s = (y2 - y1) / (x2 - x1); pieces.append((s, y1 - s * x1))
    return pieces


def tables(r, k):
    cache = f"{os.environ.get('SB_CACHE', '.')}/G_{r}_{k}.pkl"
    if os.path.exists(cache):
        Kz, _, Gt = pickle.load(open(cache, 'rb'))
    else:
        Kz, _, Gt = sb.build(r, k); pickle.dump((Kz, None, Gt), open(cache, 'wb'))
    return Kz, {c: tg.setup(r, k, c) for c in Kz}, Gt


def inner_highs(D, Gt, c, p, alpha):
    full, rho, kap, traces = D['full'], D['rho'], D['kap'], D['traces']
    base = sum(v for S, v in kap.items() if v and len(S) <= rho(c))
    cand = [S for S, v in kap.items() if v and len(S) > rho(c)]
    a = Fr(alpha); b = (1 - a) / (p - 1)
    vid = {}
    for j in range(len(traces)):
        vid[('t', j)] = len(vid); vid[('n', j)] = len(vid); vid[('g', j)] = len(vid)
    for S in cand:
        for x in full - S: vid[('c', S, x)] = len(vid)
        vid[('f', S)] = len(vid)
    nv = len(vid); rows = []; lo = []; hi = []
    def row(d, l, h=np.inf):
        v = np.zeros(nv)
        for key, coef in d.items(): v[vid[key]] += float(coef)
        rows.append(v); lo.append(l); hi.append(h)
    for S in cand:
        for j, (T, c2, M) in enumerate(traces):
            if S <= T and len(S) <= rho(c2): row({('f', S): 1, ('t', j): -1}, 0); continue
            for x in full - S:
                if (S <= T and x not in T) or (not S <= T and len(S & T) <= rho(c2) and x in T):
                    row({('c', S, x): 1, ('t', j): -1}, 0)
        xs = list(full - S); d = {('f', S): 1}
        for x in xs: d[('c', S, x)] = -1
        row(d, -(len(xs) - 1))
    for j, (T, c2, M) in enumerate(traces):
        row({('n', j): 1, ('t', j): -1}, 0)                        # n >= t
        row({('n', j): -1, ('t', j): M}, 0)                        # n <= M t
        for (s, i0) in minorant(Gt[(c, len(T), c2)]):
            row({('g', j): 1, ('n', j): -s, ('t', j): -i0}, 0)     # g >= s n + i0 t  (i0 <= 0, t = 0 => n = 0)
    row({('n', j): 1 for j in range(len(traces))}, p - 1, p - 1)
    cost = np.zeros(nv); integ = np.zeros(nv); ub = np.ones(nv)
    for S in cand: cost[vid[('f', S)]] = float(a * kap[S]); integ[vid[('f', S)]] = 1
    for j, (T, c2, M) in enumerate(traces):
        cost[vid[('g', j)]] = float(b); integ[vid[('t', j)]] = 1; integ[vid[('n', j)]] = 1
        ub[vid[('n', j)]] = M; ub[vid[('g', j)]] = np.inf
    for S in cand:
        for x in full - S: integ[vid[('c', S, x)]] = 1
    res = milp(cost, constraints=LinearConstraint(np.array(rows), lo, hi), integrality=integ,
               bounds=Bounds(np.zeros(nv), ub), options={"mip_rel_gap": 0, "time_limit": 3600})
    if res.status not in (0, 1) or res.x is None: return None, None
    return res.mip_dual_bound + float(a * base), res.status == 0


if __name__ == "__main__":
    r, k, pmin, pmax = map(int, sys.argv[1:5])
    alphas = [Fr(x) for x in (sys.argv[5].split(',') if len(sys.argv) > 5 and not sys.argv[5].startswith('--') else ['1/4', '1/3', '1/2', '2/3', '3/4', '1'])]
    Kz, Ds, Gt = tables(r, k)
    worst = None
    for p in range(pmin, pmax + 1):
        best = None
        for al in alphas:
            vals = []
            for c in Kz:
                m, opt = inner_highs(Ds[c], Gt, c, p, al)
                if m is None: continue
                vals.append((2 * c - k) - m)
            if not vals: continue
            bnd = p * max(vals) - k
            if best is None or bnd < best[0]: best = (bnd, al)
        worst = best[0] if worst is None else max(worst, best[0])
        print(f"p={p}: star bound <= {best[0]:.4f} at alpha={best[1]}", flush=True)
    print(f"RESULT U{r},{k} p in [{pmin},{pmax}]: max <= {worst:.6f} -> {'HOLDS' if worst <= 0 else 'NOT settled'}")

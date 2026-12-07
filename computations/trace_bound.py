#!/usr/bin/env python3
"""Trace bound for the collapse-charging criterion (notes Theorem 10.3, section 12.9), uniform closure
U_{r,k} with a single positive size c = r - 1 (i.e. 2(r-2) <= k < 2(r-1)).

Setting.  P = family of c-sets with pairwise intersecting complements, served by one residual.
value(P) <= V(P) = sum_{C in P} (w - h_C) - k, where w = 2c - k and h_C = sum of kappa(S) over the
confinement-forced S strictly inside C (S closed, U_P(S) = S), kappa(S) = (k - 2|S|)/C(k-|S|, c-|S|)
for |S| < k/2.  With rho = 2c - k, for S inside C:
   |S| <= rho                      : S is forced (rigid);
   |S| >  rho : S is forced  iff  every x in C - S is cut by some trace T = C cap C' (C' in P - C):
                (S <= T and x not in T)  or  (|S cap T| <= rho and x in T).
So h_C depends only on the trace family Tr(C).  A trace T has rho+1 <= |T| <= c-1 and carries at most
M_|T| = C(k-c, c-|T|) members of P.  Hence, with H(m) = min{ h(Tr) : sum_T M_|T| >= m },
     value(P) <= V(P) <= p (w - H(p-1)) - k        (p = |P|).
H(m) is computed by a MILP over one c-set (scipy/HiGHS).  If max_p p (w - H(p-1)) <= k, then
max_P value(P) <= 0 and Theorem 10.3 gives  sum_i ex_i <= W0 < 0  for every lattice with Max-J
closure U_{r,k}.
Usage: python3 trace_bound.py r k [exact]   (exact: re-derive H(m) by exhaustive enumeration, Fractions)"""
import sys
from fractions import Fraction as Fr
from math import comb
from itertools import combinations
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds


def setup(r, k):
    c = r - 1; rho = 2 * c - k; w = 2 * c - k
    assert 0 < w and 2 * (c - 1) <= k, "need a single positive size c = r-1"
    pts = range(c)
    subs = [frozenset(s) for t in range(c + 1) for s in combinations(pts, t)]
    kap = {S: (Fr(k - 2 * len(S), comb(k - len(S), c - len(S))) if 2 * len(S) < k and S else Fr(0)) for S in subs}   # empty set: not charged (the residual's own -k)
    traces = [T for T in subs if rho + 1 <= len(T) <= c - 1]
    M = {T: comb(k - c, c - len(T)) for T in traces}
    return c, rho, w, subs, kap, traces, M


def H(r, k, m, data=None):
    c, rho, w, subs, kap, traces, M = data or setup(r, k)
    full = frozenset(range(c))
    rigid = [S for S in subs if len(S) <= rho and S != full]
    base = sum(kap[S] for S in rigid)
    cand = [S for S in subs if rho < len(S) < c and kap[S] > 0]
    # variables: t_T (traces), cut_{S,x}, forced_S
    vid = {}
    for T in traces: vid[('t', T)] = len(vid)
    for S in cand:
        for x in full - S: vid[('c', S, x)] = len(vid)
        vid[('f', S)] = len(vid)
    n = len(vid); A = []; lo = []; hi = []
    def row(d, l, h):
        a = np.zeros(n)
        for key, v in d.items(): a[vid[key]] += v
        A.append(a); lo.append(l); hi.append(h)
    for S in cand:
        for x in full - S:
            for T in traces:
                if (S <= T and x not in T) or (len(S & T) <= rho and x in T):
                    row({('c', S, x): 1, ('t', T): -1}, 0, np.inf)            # cut >= t_T
        xs = list(full - S)
        d = {('f', S): 1}
        for x in xs: d[('c', S, x)] = d.get(('c', S, x), 0) - 1
        row(d, -(len(xs) - 1), np.inf)                                         # forced >= sum cut - (|xs|-1)
    row({('t', T): M[T] for T in traces}, m, np.inf)                           # capacity
    cost = np.zeros(n)
    for S in cand: cost[vid[('f', S)]] = float(kap[S])
    res = milp(cost, constraints=LinearConstraint(np.array(A), lo, hi), integrality=np.ones(n),
               bounds=Bounds(0, 1), options={"mip_rel_gap": 0})
    if res.status != 0: return None, None
    # exact objective of the optimal solution (an upper bound for H; with gap 0 it is H)
    x = np.round(res.x).astype(int)
    exact = base + sum(kap[S] for S in cand if x[vid[('f', S)]] == 1)
    lb = res.mip_dual_bound + float(base)
    return exact, lb


def h_of(traces_chosen, data):
    """Exact h(Tr): forced-set cost inside C for a given trace family (rigid sets included)."""
    c, rho, w, subs, kap, traces, M = data
    full = frozenset(range(c)); tot = Fr(0)
    for S in subs:
        if S == full or kap[S] == 0: continue
        if len(S) <= rho: tot += kap[S]; continue
        if all(any((S <= T and x not in T) or (len(S & T) <= rho and x in T) for T in traces_chosen) for x in full - S):
            tot += kap[S]
    return tot


def H_exact(m, data):
    """Exact H(m) by enumerating MINIMAL trace families (h is monotone in the family); a minimal family
    with capacity >= m has at most floor(m / M_min) + 1 traces."""
    from itertools import combinations as comb_
    c, rho, w, subs, kap, traces, M = data
    if m <= 0: return h_of([], data)
    Mmin = min(M.values()); qmax = m // Mmin + 1
    best = None
    for q in range(1, qmax + 1):
        for fam in comb_(traces, q):
            cap = sum(M[T] for T in fam)
            if cap < m or any(cap - M[T] >= m for T in fam): continue      # keep minimal families only
            h = h_of(fam, data)
            if best is None or h < best: best = h
    return best


if __name__ == "__main__":
    r, k = int(sys.argv[1]), int(sys.argv[2])
    data = setup(r, k); c, rho, w, subs, kap, traces, M = data
    pmax = comb(k - 1, k - c - 1)                        # EKR bound for pairwise intersecting complements
    worst = None; m = 0
    print(f"U{r},{k}: c={c} w={w} rho={rho} traces {len(traces)} EKR pmax={pmax}")
    for p in range(1, pmax + 1):
        h, lb = H(r, k, p - 1, data)
        if h is None: print(f"p={p}: capacity infeasible"); break
        bound = p * (w - lb) - k
        if worst is None or bound > worst[0]: worst = (bound, p, h)
        if p <= 5 or p % 10 == 0: print(f"p={p}: H(p-1) = {h} (~{float(h):.4f}, solver lb {lb:.6f})  p(w-H)-k <= {bound:.4f}", flush=True)
        if w - lb <= 0: print(f"p={p}: H >= w, all larger p give value <= -k"); break
    print(f"max over p of p(w - H(p-1)) - k <= {worst[0]:.6f} (at p={worst[1]})  =>  "
          f"{'criterion HOLDS: max value(P) <= 0' if worst[0] <= 0 else 'not settled by the trace bound'}")
    if len(sys.argv) > 3 and sys.argv[3] == 'exact':
        # exact re-derivation for p = 1 .. p*, where p* is the first p with H(p-1) >= w; H is monotone in m,
        # so every p >= p* gives p (w - H(p-1)) - k <= -k.
        ex_worst = None
        for p in range(1, pmax + 1):
            h = H_exact(p - 1, data)
            b = p * (w - h) - k
            print(f"  exact: p={p}  H(p-1) = {h}  bound p(w-H)-k = {b}", flush=True)
            ex_worst = b if ex_worst is None else max(ex_worst, b)
            if h >= w: break
        print(f"EXACT: max_p p(w - H(p-1)) - k = {ex_worst}  ->  {'max value(P) <= 0: Theorem 10.3 applies' if ex_worst <= 0 else 'not settled'}")

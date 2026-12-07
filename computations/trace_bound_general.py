#!/usr/bin/env python3
"""Trace bound (notes 12.9, Lemma 12.10 generalised) for a uniform closure U_{r,k} with any set of
positive sizes Kz = {c : k/2 < c <= r-1}.  A pattern P of positive closed sets with pairwise
intersecting complements; for C in P of size c its labelled traces are (C & C', |C'|).
With rho(c') = r - 1 - k + c' (S u C'^c is closed iff |S - C'| ... see below), for closed S < C, S != 0:
  * |S| <= rho(c)                                   -> forced (via C itself)
  * partner (T, c') with S <= T and |S| <= rho(c')   -> forced (via C')
  * partner (T, c') with S <= T, |S| > rho(c')       -> cuts every x in C - S with x not in T
  * partner (T, c') with S not<= T, |S & T| <= rho(c') -> cuts every x in (C - S) & T
  S is forced if forced outright or every x in C - S is cut.  (Proof as Lemma 12.10: the factor of C'
  in U_P(S) is C' & cl(S u C'^c), and S u C'^c, of size |S & C'| + k - c', is closed iff
  |S & C'| <= rho(c').)
A partner (T, c') with |T| = t exists only if C' != C, t >= c + c' - k + 1 (complements meet), and
c' - t <= k - c; it accounts for at most M = C(k - c, c' - t) members of P.
value(P) <= sum_C (w(C) - h_c(Tr(C))) - k  <=  p * max_c (w_c - H_c(p-1)) - k.
H_c(m) = min h over labelled trace families of capacity >= m (MILP, HiGHS, gap 0).
Adaptive grid: H is monotone, so for p in [p_i, p_{i+1}) the bound is <= p_{i+1}*(w - H(p_i - 1)) - k.
Charging denominators: N*_Z of Lemma 10.6 (EKR-sharpened) by default; 'noekr' uses N_Z.
Usage: python3 trace_bound_general.py r k [noekr]"""
import sys
from fractions import Fraction as Fr
from math import comb
from itertools import combinations
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds


def Nstar(r, k, z, ekr=True):
    """Upper bound for the number of uses of one element at a closed Z, |Z| = z (notes Lemma 10.6):
    the positive closed C > Z of all uses are pairwise compatible, i.e. their complements (closed, of
    size k - c) pairwise intersect inside [k] - Z.  Layer by layer EKR: C(n-1, s-1) if n >= 2s, else C(n, s).
    With ekr=False: N_Z = #{positive C > Z} (Theorem 10.3 as first stated)."""
    Kz = [cc for cc in range(r) if 2 * cc > k]
    n = k - z; tot = 0
    for cc in Kz:
        if cc <= z: continue
        s = k - cc
        tot += comb(n - 1, s - 1) if (ekr and n >= 2 * s and s >= 1) else comb(n, s)
    return tot


EKR = True


def setup(r, k, c):
    Kz = [cc for cc in range(r) if 2 * cc > k]
    N = {z: Nstar(r, k, z, EKR) for z in range(k)}
    rho = lambda cc: r - 1 - k + cc
    pts = range(c); full = frozenset(pts)
    subs = [frozenset(s) for t in range(c) for s in combinations(pts, t)]          # proper subsets of C
    kap = {S: (Fr(k - 2 * len(S), N[len(S)]) if S and 2 * len(S) < k else Fr(0)) for S in subs}
    traces = []
    for c2 in Kz:
        for t in range(0, c + 1):
            if t < c + c2 - k + 1 or c2 - t < 0 or c2 - t > k - c: continue
            if c2 == c and t == c: continue
            for T in combinations(pts, t):
                traces.append((frozenset(T), c2, comb(k - c, c2 - t)))
    return dict(c=c, w=2 * c - k, rho=rho, full=full, subs=subs, kap=kap, traces=traces, Kz=Kz)


def H(m, D, want_family=False):
    c, rho, full, subs, kap, traces = D['c'], D['rho'], D['full'], D['subs'], D['kap'], D['traces']
    base = Fr(0); cand = []
    for S in subs:
        if kap[S] == 0: continue
        if len(S) <= rho(c): base += kap[S]
        else: cand.append(S)
    vid = {}
    for j in range(len(traces)): vid[('t', j)] = len(vid)
    for S in cand:
        for x in full - S: vid[('c', S, x)] = len(vid)
        vid[('f', S)] = len(vid)
    n = len(vid); rows = []; lo = []
    def row(d, l):
        a = np.zeros(n)
        for key, v in d.items(): a[vid[key]] += v
        rows.append(a); lo.append(l)
    for S in cand:
        for j, (T, c2, M) in enumerate(traces):
            if S <= T and len(S) <= rho(c2):
                row({('f', S): 1, ('t', j): -1}, 0)                              # forced outright
                continue
            for x in full - S:
                if (S <= T and x not in T) or (not S <= T and len(S & T) <= rho(c2) and x in T):
                    row({('c', S, x): 1, ('t', j): -1}, 0)
        xs = list(full - S); d = {('f', S): 1}
        for x in xs: d[('c', S, x)] = -1
        row(d, -(len(xs) - 1))
    row({('t', j): M for j, (T, c2, M) in enumerate(traces)}, m)
    cost = np.zeros(n)
    for S in cand: cost[vid[('f', S)]] = float(kap[S])
    res = milp(cost, constraints=LinearConstraint(np.array(rows), lo, np.inf), integrality=np.ones(n),
               bounds=Bounds(0, 1), options={"mip_rel_gap": 0})
    if res.status != 0: return None, None
    x = np.round(res.x).astype(int)
    exact = base + sum(kap[S] for S in cand if x[vid[('f', S)]] == 1)
    if want_family:
        fam = [traces[j] for j in range(len(traces)) if x[vid[('t', j)]] == 1]
        return exact, res.mip_dual_bound + float(base), fam
    return exact, res.mip_dual_bound + float(base)


if __name__ == "__main__":
    r, k = int(sys.argv[1]), int(sys.argv[2])
    EKR = not (len(sys.argv) > 3 and sys.argv[3] == 'noekr')
    Kz = [cc for cc in range(r) if 2 * cc > k]
    Ds = {c: setup(r, k, c) for c in Kz}
    print(f"U{r},{k} ({'N*_Z (EKR)' if EKR else 'N_Z'}): positive sizes {Kz}, weights {[2*c-k for c in Kz]}, traces {[len(Ds[c]['traces']) for c in Kz]}", flush=True)
    cacheH = {}
    def Hlb(c, m):
        if (c, m) not in cacheH: cacheH[(c, m)] = H(m, Ds[c])
        return cacheH[(c, m)]
    # grid of p values
    grid = [1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 32, 36, 40, 48, 56, 64, 80, 96, 128, 160, 192, 256, 320, 384, 512, 768, 1024, 1536, 2048]   # same grid as trace_bound_cpsat.py
    worst = -10**9; done = False
    for i, p in enumerate(grid):
        pn = grid[i + 1] if i + 1 < len(grid) else None
        best_slope = -10**9; info = []
        for c in Kz:
            ex, lb = Hlb(c, p - 1)
            if ex is None: info.append(f"c={c}: infeasible"); continue
            slope = (2 * c - k) - lb
            best_slope = max(best_slope, slope); info.append(f"c={c}: H={ex} (~{float(ex):.4f})")
        if best_slope == -10**9: print(f"p={p}: no capacity, done"); done = True; break
        hi = (pn - 1) if pn else p
        b = hi * best_slope - k if best_slope > 0 else p * best_slope - k
        worst = max(worst, b)
        print(f"p in [{p},{hi}]: {'; '.join(info)}  bound <= {b:.4f}", flush=True)
        if best_slope <= 0: print(f"p >= {p}: every size has H >= w, value <= -k"); done = True; break
    print(f"RESULT U{r},{k}: max value(P) <= {worst:.6f}  ->  {'criterion HOLDS' if worst <= 0 and done else 'NOT settled by the trace bound'}")


# ---------------------------------------------------------------- exact re-derivation (no MILP)
def h_of(fam, D):
    """Exact forced cost inside C for a labelled trace family fam = [(T, c2, M), ...] (rigid sets included)."""
    c, rho, full, subs, kap = D['c'], D['rho'], D['full'], D['subs'], D['kap']
    tot = Fr(0)
    for S in subs:
        if kap[S] == 0: continue
        if len(S) <= rho(c): tot += kap[S]; continue
        cut = set(); forced = False
        for (T, c2, M) in fam:
            if S <= T:
                if len(S) <= rho(c2): forced = True; break
                cut |= full - S - T
            elif len(S & T) <= rho(c2): cut |= (full - S) & T
        if forced or cut == full - S: tot += kap[S]
    return tot


def H_exact(m, D):
    """Exact H(m) = min h over labelled trace families with capacity >= m.  h is monotone in the family,
    so it suffices to scan minimal families (no trace removable); they have at most m // Mmin + 1 traces.
    h is invariant under permutations of C, so the first (largest-capacity) trace is taken from one
    representative per (|T|, c2).  Returns (H, a minimising family)."""
    from itertools import combinations as cmb
    traces = D['traces']
    if m <= 0: return h_of([], D), []
    Mmin = min(M for (_, _, M) in traces); qmax = m // Mmin + 1
    reps = {}
    for tr in traces:
        T, c2, M = tr
        if (len(T), c2) not in reps and T == frozenset(range(len(T))): reps[(len(T), c2)] = tr
    best = (None, None)
    for q in range(1, qmax + 1):
        for first in reps.values():
            # remaining traces have capacity <= first's (order: first has the max capacity)
            rest = [tr for tr in traces if tr[2] <= first[2] and tr != first]
            for others in cmb(rest, q - 1):
                fam = (first,) + others
                cap = sum(M for (_, _, M) in fam)
                if cap < m or any(cap - M >= m for (_, _, M) in fam): continue
                h = h_of(fam, D)
                if best[0] is None or h < best[0]: best = (h, fam)
    return best

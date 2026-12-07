#!/usr/bin/env python3
"""Star bound: a two-level strengthening of the trace bound (notes 12.11), single positive size or mixed.

For a pattern P (p = |P|) and any alpha in [0, 1], since every C' is a partner of exactly p - 1 sets,
    sum_C h_C = sum_C [ alpha h_C + (1 - alpha)/(p - 1) sum_{C' != C} h_{C'} ].
Fix C.  Its partners split into CLASSES by labelled trace (T, c2): C' = T u A' with A' a (c2-|T|)-subset
of C^c.  Two partners C', C'' of the same class meet in T u (A' & A''), so the trace family of C'
contains (T, |C|) and (T u (A' & A''), c2) for every other C'' of the class.  h is monotone in the trace
family, hence h_{C'} >= h_view(C') computed from these traces alone, and
    sum_{C' != C} h_{C'} >= sum_classes G_class(n_class),
    G_(t, c2)(n) = min over n distinct (c2-t)-subsets A'_1..A'_n of C^c of sum_j h_view(T u A'_j).
Therefore value(P) = sum_C (w_C - h_C) - k <= p * max_C [ w_C - alpha h(Tr(C)) - (1-alpha)/(p-1) sum G ] - k,
where the max over C runs over all labelled trace configurations (traces j with multiplicities
n_j <= M_j, sum n_j = p - 1).  alpha = 1 is the plain trace bound.

The inner minimisation is solved by CP-SAT in integer arithmetic (all rationals scaled by a common
denominator), so an OPTIMAL status gives the bound exactly.  G tables are computed by exhaustive search
over n-subsets (Fractions).
Usage: python3 star_bound.py r k [alphas, comma-separated, default 0,1/4,1/2,3/4,1] [pmin] [pmax]"""
import sys
from fractions import Fraction as Fr
from math import comb, lcm
from itertools import combinations
from functools import lru_cache
from ortools.sat.python import cp_model
import trace_bound_general as tg


def G_table(r, k, c, t, c2, D2):
    """G(n) for n = 0..M: min over n distinct o-subsets (o = c2 - t) of the (k-c)-set C^c of the sum of
    h_view.  Partner coordinates: C' = {0..c2-1}, T = {0..t-1}, A' = {t..c2-1}."""
    o = c2 - t; out = list(range(k - c))
    subsets = [frozenset(a) for a in combinations(out, o)]
    T = frozenset(range(t))
    hcache = {}
    def hview(Ai, others):
        # map A' (sorted) to positions t..c2-1
        pos = {x: t + i for i, x in enumerate(sorted(Ai))}
        Xs = frozenset(frozenset(pos[x] for x in (Ai & Aj)) for Aj in others)
        key = Xs
        if key not in hcache:
            fam = [(T, c, 0)] + [(T | X, c2, 0) for X in Xs]
            hcache[key] = tg.h_of(fam, D2)
        return hcache[key]
    M = len(subsets); G = [Fr(0)] + [None] * M
    # exhaustive with symmetry: fix the first subset (all o-subsets are equivalent under Sym(C^c))
    first = subsets[0]; rest = subsets[1:]
    for n in range(1, M + 1):
        best = None
        for others in combinations(rest, n - 1):
            fam = (first,) + others
            tot = sum(hview(A, [B for B in fam if B != A]) for A in fam)
            if best is None or tot < best: best = tot
        G[n] = best
    return G


def build(r, k):
    Kz = [cc for cc in range(r) if 2 * cc > k]
    Ds = {c: tg.setup(r, k, c) for c in Kz}
    Gt = {}
    for c in Kz:
        for (T, c2, M) in Ds[c]['traces']:
            key = (c, len(T), c2)
            if key not in Gt:
                Gt[key] = G_table(r, k, c, len(T), c2, Ds[c2])
                print(f"  G[c={c}, t={len(T)}, c2={c2}] = {[str(x) for x in Gt[key]]}", flush=True)
    return Kz, Ds, Gt


def inner_min(c, Ds, Gt, p, alpha, workers=4, tlimit=1800):
    """min over configurations of C (size c) with p-1 partners of alpha*h + (1-alpha)/(p-1) * sum G."""
    D = Ds[c]; full = D['full']; rho = D['rho']; kap = D['kap']; traces = D['traces']
    base = sum(v for S, v in kap.items() if v and len(S) <= rho(c))
    cand = [S for S, v in kap.items() if v and len(S) > rho(c)]
    a = Fr(alpha); bcoef = (1 - a) / (p - 1) if p > 1 else Fr(0)
    terms = []
    md = cp_model.CpModel()
    tv = [md.NewBoolVar("t") for _ in traces]
    for S in cand:
        f = md.NewBoolVar("f"); cuts = {x: [] for x in full - S}
        for j, (T, c2, M) in enumerate(traces):
            if S <= T and len(S) <= rho(c2): md.AddImplication(tv[j], f); continue
            for x in full - S:
                if (S <= T and x not in T) or (not S <= T and len(S & T) <= rho(c2) and x in T): cuts[x].append(tv[j])
        ors = []
        for x, lst in cuts.items():
            if not lst: ors = None; break
            o = md.NewBoolVar("o"); md.AddBoolOr(lst).OnlyEnforceIf(o); md.AddBoolAnd([v.Not() for v in lst]).OnlyEnforceIf(o.Not()); ors.append(o)
        if ors is not None: md.AddBoolOr([o.Not() for o in ors] + [f])
        terms.append((a * kap[S], f))
    nsum = []
    for j, (T, c2, M) in enumerate(traces):
        G = Gt[(c, len(T), c2)]
        ys = [md.NewBoolVar("y") for _ in range(M + 1)]
        md.AddExactlyOne(ys)
        md.Add(ys[0] == 0).OnlyEnforceIf(tv[j]); md.Add(ys[0] == 1).OnlyEnforceIf(tv[j].Not())
        for n in range(1, M + 1):
            terms.append((bcoef * G[n], ys[n])); nsum.append((n, ys[n]))
    md.Add(sum(n * y for n, y in nsum) == p - 1)
    L = lcm(*[q.denominator for q, _ in terms if q], 1)
    md.Minimize(sum(int(q * L) * v for q, v in terms if q))
    so = cp_model.CpSolver(); so.parameters.num_workers = workers; so.parameters.max_time_in_seconds = tlimit
    st = so.Solve(md)
    if st == cp_model.INFEASIBLE: return None, True
    lb = Fr(int(round(so.BestObjectiveBound())), L) + a * base
    return lb, st == cp_model.OPTIMAL


if __name__ == "__main__":
    r, k = int(sys.argv[1]), int(sys.argv[2])
    alphas = [Fr(x) for x in (sys.argv[3].split(',') if len(sys.argv) > 3 else ['0', '1/4', '1/2', '3/4', '1'])]
    Kz, Ds, Gt = build(r, k)
    pmin = int(sys.argv[4]) if len(sys.argv) > 4 else 2
    pmax = int(sys.argv[5]) if len(sys.argv) > 5 else 2048
    worst = None; allopt = True
    for p in range(pmin, pmax + 1):
        best = None
        for al in alphas:
            vals = []
            for c in Kz:
                m, opt = inner_min(c, Ds, Gt, p, al)
                if m is None: continue
                allopt &= opt; vals.append((2 * c - k) - m)
            if not vals: continue
            b = p * max(vals) - k
            if best is None or b < best[0]: best = (b, al)
        if best is None: print(f"p={p}: no configuration (capacity exhausted)"); break
        worst = best[0] if worst is None else max(worst, best[0])
        print(f"p={p}: bound {best[0]} (~{float(best[0]):.4f}) at alpha={best[1]}", flush=True)
    print(f"RESULT U{r},{k}: star bound max value(P) <= {worst} (~{float(worst):.4f}){'' if allopt else ' (some solves not optimal: bounds used)'}")

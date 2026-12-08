#!/usr/bin/env python3
"""Star bound (notes 12.14), solved exactly by TYPE-PROFILE decomposition.

Setting: one positive size c (a set C of the pattern), p - 1 partners.  A labelled trace j has a TYPE
y = (|T|, c2) with capacity M_y = C(k - c, c2 - |T|) and partner-cost table G_y (star_bound.G_table).
Star inner problem, for alpha in [0, 1] and beta = (1 - alpha)/(p - 1):
    I(p) = min over trace families Phi, multiplicities 1 <= n_j <= M_{y(j)} with sum n_j = p - 1, of
           alpha h(Phi) + beta sum_j G_{y(j)}(n_j).
Decomposition.  For a profile tau = (a_y)_y (number of chosen traces of each type), q = |tau|:
    h_min(tau) = min { h(Phi) : Phi has a_y traces of type y }                  (CP-SAT, exact integers)
    G_opt(tau, p) = min { sum_j G_{y(j)}(n_j) : 1 <= n_j <= M_y, sum n_j = p - 1 } (exact DP)
and  I(p) >= min( min_{|tau| < Q} [alpha h_min(tau) + beta G_opt(tau, p)],  alpha h_Q ),
where h_Q = min { h(Phi) : |Phi| = Q } is a lower bound for every family with >= Q traces (h is monotone
under adding traces).  Profiles are pruned when alpha h_min(tau) alone already reaches the target
(h_min is monotone in tau componentwise, so all extensions are pruned too).
Everything is a Fraction; the only external solver is CP-SAT for h_min / h_Q (status OPTIMAL required,
else its proven bound is used).
Usage: python3 star_types.py r k pmin pmax Q [alphas]"""
import sys, os, pickle
from fractions import Fraction as Fr
from math import lcm
from functools import lru_cache
from ortools.sat.python import cp_model
import trace_bound_general as tg
from star_lagrange import tables


class HModel:
    def __init__(self, D, c):
        self.D, self.c = D, c
        full, rho, kap, traces = D['full'], D['rho'], D['kap'], D['traces']
        self.base = sum(v for S, v in kap.items() if v and len(S) <= rho(c))
        self.cand = [S for S, v in kap.items() if v and len(S) > rho(c)]
        self.types = sorted(set((len(T), c2) for (T, c2, M) in traces))
        self.M = {(len(T), c2): M for (T, c2, M) in traces}
        self.cnt = {y: sum(1 for (T, c2, M) in traces if (len(T), c2) == y) for y in self.types}
        self.forcing = []
        for S in self.cand:
            out = []; cuts = {x: [] for x in full - S}
            for j, (T, c2, M) in enumerate(traces):
                if S <= T and len(S) <= rho(c2): out.append(j); continue
                for x in full - S:
                    if (S <= T and x not in T) or (not S <= T and len(S & T) <= rho(c2) and x in T): cuts[x].append(j)
            self.forcing.append((S, out, cuts))
        self.L = lcm(*[kap[S].denominator for S in self.cand], 1)
        self.cache = {}

    def hmin(self, prof=None, q=None, tlimit=600):
        """min h with exactly prof[y] traces of each type (or exactly q traces in total)."""
        key = (tuple(sorted(prof.items())) if prof else None, q)
        if key in self.cache: return self.cache[key]
        kap, traces = self.D['kap'], self.D['traces']
        md = cp_model.CpModel()
        t = [md.NewBoolVar("t") for _ in traces]
        obj = []
        for (S, out, cuts) in self.forcing:
            f = md.NewBoolVar("f")
            for j in out: md.AddImplication(t[j], f)
            ors = []
            for x, lst in cuts.items():
                if not lst: ors = None; break
                o = md.NewBoolVar("o"); md.AddBoolOr([t[j] for j in lst]).OnlyEnforceIf(o)
                md.AddBoolAnd([t[j].Not() for j in lst]).OnlyEnforceIf(o.Not()); ors.append(o)
            if ors is not None: md.AddBoolOr([o.Not() for o in ors] + [f])
            obj.append((int(kap[S] * self.L), f))
        if prof is not None:
            for y in self.types:
                md.Add(sum(t[j] for j, (T, c2, M) in enumerate(traces) if (len(T), c2) == y) == prof.get(y, 0))
        if q is not None: md.Add(sum(t) == q)
        md.Minimize(sum(a * v for a, v in obj))
        so = cp_model.CpSolver(); so.parameters.num_workers = 4; so.parameters.max_time_in_seconds = tlimit
        st = so.Solve(md)
        if st == cp_model.INFEASIBLE: res = (None, True)
        else: res = (Fr(int(round(so.BestObjectiveBound())), self.L) + self.base, st == cp_model.OPTIMAL)
        self.cache[key] = res
        return res


def gopt(prof, Gt, c, m):
    """exact min sum G_y(n_j) over the traces of the profile, 1 <= n_j <= M_y, sum n_j = m (DP)."""
    items = [y for y, a in sorted(prof.items()) for _ in range(a)]
    INF = None
    dp = {0: Fr(0)}
    for y in items:
        G = Gt[(c,) + y]; M = len(G) - 1; nd = {}
        for s, v in dp.items():
            for n in range(1, M + 1):
                if s + n > m: break
                nv = v + G[n]
                if s + n not in nd or nv < nd[s + n]: nd[s + n] = nv
        dp = nd
    return dp.get(m)


def profiles(types, q):
    if not types:
        if q == 0: yield {}
        return
    y = types[0]
    for a in range(q + 1):
        for rest in profiles(types[1:], q - a):
            d = dict(rest)
            if a: d[y] = a
            yield d


if __name__ == "__main__":
    r, k, pmin, pmax, Q = map(int, sys.argv[1:6])
    alphas = [Fr(x) for x in (sys.argv[6].split(',') if len(sys.argv) > 6 else ['1/4', '1/3', '1/2', '2/3', '3/4'])]
    Kz, Ds, Gt = tables(r, k)
    # pruning threshold: a profile with alpha_min * h >= max target needs no further refinement
    CUT = max(Fr(2 * c - k) for c in [cc for cc in range(r) if 2 * cc > k]) / min(alphas)
    hm = {c: HModel(Ds[c], c) for c in Kz}
    # profile tables (independent of p): h_min for every profile with q < Q traces within the type counts
    prof_h = {}
    for c in Kz:
        H = hm[c]; lst = []
        hQ, okQ = H.hmin(q=Q)
        big = {}                                    # profiles known to have h_min >= CUT (pruned)
        for q in range(1, Q):
            for prof in profiles(H.types, q):
                if any(a > H.cnt[y] for y, a in prof.items()): continue
                key = tuple(sorted(prof.items()))
                parents = [tuple(sorted({**prof, y: prof[y] - 1}.items())) for y in prof]
                parents = [tuple((yy, aa) for yy, aa in pp if aa) for pp in parents]
                if any(pp in big for pp in parents): big[key] = True; continue   # monotone: h >= CUT
                h, ok = H.hmin(prof=prof)
                if h is None: continue
                if h >= CUT: big[key] = True
                lst.append((prof, h, ok))
        prof_h[c] = (lst, hQ, okQ)
        print(f"c={c}: {len(lst)} profiles solved, {len(big)} pruned (h >= {CUT}), with < {Q} traces; h_Q (|Phi| = {Q}) >= {hQ} (~{float(hQ):.4f}) {'OPT' if okQ else 'bound'}; "
              f"h(empty) = {H.hmin(prof={})[0]}", flush=True)
    worst = None
    for p in range(pmin, pmax + 1):
        best = None
        for al in alphas:
            be = (1 - al) / (p - 1); vals = []
            for c in Kz:
                lst, hQ, okQ = prof_h[c]
                I = al * hQ; arg = f"|Phi|>={Q}"
                for (prof, h, ok) in lst:
                    if al * h >= I: continue
                    g = gopt(prof, Gt, c, p - 1)
                    if g is None: continue
                    v = al * h + be * g
                    if v < I: I = v; arg = str(prof)
                vals.append(((2 * c - k) - I, c, I, arg))
            s = max(vals); b = p * s[0] - k
            if best is None or b < best[0]: best = (b, al, vals)
        worst = best[0] if worst is None else max(worst, best[0])
        print(f"p={p}: alpha={best[1]} " + '; '.join(f"c={c}: I>={float(I):.4f} at {arg}" for (_, c, I, arg) in best[2]) +
              f"  value <= {best[0]} (~{float(best[0]):.4f})", flush=True)
    print(f"RESULT U{r},{k} p in [{pmin},{pmax}]: max value(P) <= {worst} (~{float(worst):.4f}) -> {'HOLDS on this range' if worst <= 0 else 'NOT settled'}")

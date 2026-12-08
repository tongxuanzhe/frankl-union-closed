#!/usr/bin/env python3
"""Star bound (star_bound.py) solved by Lagrangian relaxation of the partner count.

Inner problem for a set C of size c with p - 1 partners (alpha in [0,1], beta = (1-alpha)/(p-1)):
    I(p) = min over trace families Phi and multiplicities 1 <= n_j <= M_j (j in Phi), sum n_j = p - 1, of
           alpha * h(Phi) + beta * sum_{j in Phi} G_j(n_j).
For every real mu (weak duality):
    I(p) >= L(mu) := mu (p - 1) + min_Phi [ alpha h(Phi) + sum_{j in Phi} c_j(mu) ],
    c_j(mu) = min_{1 <= n <= M_j} ( beta G_j(n) - mu n ).
The inner min has no capacity constraint: binary traces t_j, the forcing rules of the trace lemma, and a
cost c_j(mu) per chosen trace.  It is solved exactly by CP-SAT in integer arithmetic (all rationals scaled by
a common denominator); the solver's proven lower bound is used, so L(mu) is a rigorous lower bound
whenever the solve reports OPTIMAL (or the bound it proves).  mu is tuned by a float search; the final
mu is a rational and the final evaluation is exact.
value(P) <= p * max_c (w_c - I_c(p)) - k  (Theorem 12.13 with the star identity; notes 12.14).
Usage: python3 star_lagrange.py r k pmin pmax [alphas]"""
import sys, os, pickle
from fractions import Fraction as Fr
from math import lcm
from ortools.sat.python import cp_model
import trace_bound_general as tg


def tables(r, k):
    import star_bound as sb
    cache = f"{os.environ.get('SB_CACHE', '.')}/G_{r}_{k}.pkl"
    if os.path.exists(cache):
        Kz, _, Gt = pickle.load(open(cache, 'rb'))
    else:
        Kz, _, Gt = sb.build(r, k); pickle.dump((Kz, None, Gt), open(cache, 'wb'))
    return Kz, {c: tg.setup(r, k, c) for c in Kz}, Gt


class Inner:
    """CP-SAT model of min_Phi [ alpha h(Phi) + sum_j cost_j t_j ] for one size c; objective set per call."""
    def __init__(self, D, Gt, c):
        self.D, self.Gt, self.c = D, Gt, c
        full, rho, kap, traces = D['full'], D['rho'], D['kap'], D['traces']
        self.base = sum(v for S, v in kap.items() if v and len(S) <= rho(c))
        self.cand = [S for S, v in kap.items() if v and len(S) > rho(c)]
        self.forcing = []        # (S, list of trace indices forcing S outright, {x: [trace indices cutting x]})
        for S in self.cand:
            out = []; cuts = {x: [] for x in full - S}
            for j, (T, c2, M) in enumerate(traces):
                if S <= T and len(S) <= rho(c2): out.append(j); continue
                for x in full - S:
                    if (S <= T and x not in T) or (not S <= T and len(S & T) <= rho(c2) and x in T): cuts[x].append(j)
            self.forcing.append((S, out, cuts))

    def costs(self, beta, mu):
        res = []
        for (T, c2, M) in self.D['traces']:
            G = self.Gt[(self.c, len(T), c2)]
            res.append(min(beta * G[n] - mu * n for n in range(1, M + 1)))
        return res

    def solve(self, alpha, tcost, workers=4, tlimit=600):
        """Exact min of alpha*h + sum tcost_j t_j (Fractions in, Fraction lower bound out)."""
        kap = self.D['kap']; alpha = Fr(alpha)
        coefs = [alpha * kap[S] for S in self.cand] + list(tcost)
        L = lcm(*[q.denominator for q in coefs if q], 1)
        md = cp_model.CpModel()
        t = [md.NewBoolVar("t") for _ in self.D['traces']]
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
            q = alpha * kap[S]
            if q: obj.append((int(q * L), f))
        for j, q in enumerate(tcost):
            if q: obj.append((int(q * L), t[j]))
        md.Minimize(sum(a * v for a, v in obj))
        so = cp_model.CpSolver(); so.parameters.num_workers = workers; so.parameters.max_time_in_seconds = tlimit
        st = so.Solve(md)
        lb = Fr(int(round(so.BestObjectiveBound())), L) + alpha * self.base
        return lb, st == cp_model.OPTIMAL

    def L(self, p, alpha, mu, **kw):
        alpha = Fr(alpha); mu = Fr(mu); beta = (1 - alpha) / (p - 1)
        lb, opt = self.solve(alpha, self.costs(beta, mu), **kw)
        return mu * (p - 1) + lb, opt


def best_bound(inn, p, alpha, mus):
    best = None
    for mu in mus:
        v, opt = inn.L(p, alpha, mu, tlimit=300)
        if best is None or v > best[0]: best = (v, mu, opt)
    return best


if __name__ == "__main__":
    r, k, pmin, pmax = map(int, sys.argv[1:5])
    alphas = [Fr(x) for x in (sys.argv[5].split(',') if len(sys.argv) > 5 else ['1/2'])]
    Kz, Ds, Gt = tables(r, k)
    inns = {c: Inner(Ds[c], Gt, c) for c in Kz}
    worst = None
    for p in range(pmin, pmax + 1):
        rowbest = None
        for al in alphas:
            vals = []
            for c in Kz:
                # coarse grid of rational mu, then refine around the best
                grid = [Fr(i, 8) for i in range(0, 25)]
                v, mu, opt = best_bound(inns[c], p, al, grid)
                fine = [mu + Fr(d, 64) for d in range(-8, 9) if mu + Fr(d, 64) >= 0]
                v, mu, opt = best_bound(inns[c], p, al, fine)
                vals.append(((2 * c - k) - v, c, v, mu, opt))
            s = max(vals)
            b = p * s[0] - k
            if rowbest is None or b < rowbest[0]: rowbest = (b, al, vals)
        worst = rowbest[0] if worst is None else max(worst, rowbest[0])
        info = '; '.join(f"c={c}: I>={v} (~{float(v):.4f}) mu={mu}{'' if opt else ' [bound]'}" for (_, c, v, mu, opt) in rowbest[2])
        print(f"p={p}: alpha={rowbest[1]} {info}  value bound <= {rowbest[0]} (~{float(rowbest[0]):.4f})", flush=True)
    print(f"RESULT U{r},{k} p in [{pmin},{pmax}]: max value(P) <= {worst} (~{float(worst):.4f}) -> {'HOLDS on this range' if worst <= 0 else 'NOT settled'}")

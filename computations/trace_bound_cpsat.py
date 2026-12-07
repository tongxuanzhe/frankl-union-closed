#!/usr/bin/env python3
"""Second, independent solver for the trace bound (trace_bound_general.py): the same model of H_c(m),
built here from scratch and solved by OR-tools CP-SAT in INTEGER arithmetic.  Every kappa is a
rational; all costs are scaled by L = lcm of their denominators, so an OPTIMAL status gives H_c(m)
exactly (as a Fraction), with no floating point anywhere.

Model for one positive size c (points 0..c-1 of C):
  t_j in {0,1}  for every labelled trace j = (T, c2), capacity M_j = C(k-c, c2-|T|)
  f_S in {0,1}  for every candidate S < C (|S| > rho(c), kappa(S) > 0): 'S is not forced' is allowed
                only if some x in C - S is cut by no chosen trace, and no chosen trace forces S outright.
  Encoded as: f_S >= t_j for every trace j forcing S outright;
              f_S >= 1 - sum_x (1 - cut_{S,x}),  cut_{S,x} >= t_j for every trace j cutting x.
  sum_j M_j t_j >= m;   minimise sum kappa(S) f_S.
Usage: python3 trace_bound_cpsat.py r k [noekr]"""
import sys
from fractions import Fraction as Fr
from math import comb, lcm
from itertools import combinations
from ortools.sat.python import cp_model


def nstar(r, k, z, ekr):
    n = k - z; tot = 0
    for c in range(r):
        if 2 * c <= k or c <= z: continue
        s = k - c
        tot += comb(n - 1, s - 1) if (ekr and n >= 2 * s and s >= 1) else comb(n, s)
    return tot


class Model:
    def __init__(self, r, k, c, ekr):
        self.c = c; self.rho = lambda cc: r - 1 - k + cc
        Kz = [cc for cc in range(r) if 2 * cc > k]
        full = frozenset(range(c)); self.full = full
        self.kap = {}
        for s in range(1, c):
            if 2 * s >= k: continue
            for S in combinations(range(c), s):
                self.kap[frozenset(S)] = Fr(k - 2 * s, nstar(r, k, s, ekr))
        self.base = sum(v for S, v in self.kap.items() if len(S) <= self.rho(c))
        self.cand = [S for S in self.kap if len(S) > self.rho(c)]
        self.traces = []
        for c2 in Kz:
            for t in range(c + 1):
                if t < c + c2 - k + 1 or c2 - t < 0 or c2 - t > k - c or (c2 == c and t == c): continue
                for T in combinations(range(c), t):
                    self.traces.append((frozenset(T), c2, comb(k - c, c2 - t)))
        self.L = lcm(*[v.denominator for v in self.kap.values()])

    def H(self, m, workers=8, tlimit=3600):
        md = cp_model.CpModel()
        t = [md.NewBoolVar(f"t{j}") for j in range(len(self.traces))]
        obj = []
        for S in self.cand:
            f = md.NewBoolVar("f")
            cuts = {x: [] for x in self.full - S}
            for j, (T, c2, M) in enumerate(self.traces):
                if S <= T and len(S) <= self.rho(c2):
                    md.AddImplication(t[j], f); continue
                for x in self.full - S:
                    if (S <= T and x not in T) or (not S <= T and len(S & T) <= self.rho(c2) and x in T):
                        cuts[x].append(t[j])
            # f = 1 is forced when every x has some chosen cutting trace: f >= AND_x OR(cuts[x])
            ors = []
            for x, lst in cuts.items():
                if not lst: ors = None; break
                o = md.NewBoolVar("o"); md.AddBoolOr(lst).OnlyEnforceIf(o); md.AddBoolAnd([v.Not() for v in lst]).OnlyEnforceIf(o.Not())
                ors.append(o)
            if ors is not None:
                md.AddBoolOr([o.Not() for o in ors] + [f])
            obj.append((int(self.kap[S] * self.L), f))
        md.Add(sum(M * t[j] for j, (_, _, M) in enumerate(self.traces)) >= m)
        md.Minimize(sum(a * v for a, v in obj))
        so = cp_model.CpSolver(); so.parameters.num_workers = workers; so.parameters.max_time_in_seconds = tlimit
        st = so.Solve(md)
        if st == cp_model.INFEASIBLE: return None, True
        self.last_family = [self.traces[j] for j in range(len(t)) if so.Value(t[j])] if st in (cp_model.OPTIMAL, cp_model.FEASIBLE) else None
        lb = Fr(int(round(so.BestObjectiveBound())), self.L) + self.base
        val = Fr(int(round(so.ObjectiveValue())), self.L) + self.base
        return (val if st == cp_model.OPTIMAL else lb), st == cp_model.OPTIMAL


if __name__ == "__main__":
    r, k = int(sys.argv[1]), int(sys.argv[2]); ekr = not (len(sys.argv) > 3 and sys.argv[3] == 'noekr')
    Kz = [cc for cc in range(r) if 2 * cc > k]
    Ms = {c: Model(r, k, c, ekr) for c in Kz}
    print(f"U{r},{k} CP-SAT, {'N*_Z (EKR)' if ekr else 'N_Z'}; sizes {Kz}; traces {[len(Ms[c].traces) for c in Kz]}", flush=True)
    grid = [1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 32, 36, 40, 48, 56, 64, 80, 96, 128, 160, 192, 256, 320, 384, 512, 768, 1024, 1536, 2048]
    worst = None; ok = True
    for i, p in enumerate(grid):
        hi = grid[i + 1] - 1 if i + 1 < len(grid) else p
        slopes = []; info = []
        for c in Kz:
            h, opt = Ms[c].H(p - 1)
            if h is None: info.append(f"c={c}: cap<{p-1}"); continue
            ok &= opt
            slopes.append((2 * c - k) - h); info.append(f"c={c}: H{'=' if opt else '>='}{h} (~{float(h):.4f})")
        if not slopes: print(f"p={p}: no capacity"); break
        s = max(slopes); b = (hi if s > 0 else p) * s - k
        worst = b if worst is None else max(worst, b)
        print(f"p in [{p},{hi}]: {'; '.join(info)}  bound <= {b} (~{float(b):.4f})", flush=True)
        if s <= 0: print(f"p >= {p}: H_c >= w_c for every c"); break
    print(f"RESULT U{r},{k}: max value(P) <= {worst} (~{float(worst):.6f}) -> "
          f"{'criterion HOLDS' if worst <= 0 else 'NOT settled'}{'' if ok else ' (some H only bounded, not optimal)'}")

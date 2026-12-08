#!/usr/bin/env python3
"""U_{9,14} star bound, witness-directed (notes 12.15).  One positive size c = 8.

Target: for every pattern P with p members, value(P) <= p (w - I(p)) - k with w = 2, so value <= 0 iff
I(p) >= 2 - 14/p.  Star identity (notes 12.14 of star_types.py) with a fixed alpha per p:
   I(p) = min over the trace family Phi of a member C and partner counts n_j of
          alpha h(Phi) + beta sum_j G_{y(j)}(n_j),     beta = (1 - alpha)/(p - 1),  sum n_j = p - 1.
The minimum is split by q = |Phi|:
  q <= 5 : exact type profiles (star_types.HModel.hmin + gopt), as before;
  q  = 6 : ONE joint CP-SAT model (h, partner costs, partner COMPATIBILITY), see below;
  q >= 7 : alpha h_7 + (1 - alpha) g_min  (h monotone in Phi; G_y(n) >= n g_min).
Partner compatibility (new, proved).  Partners C' = T u A' (A' in C^c, |A'| = 8 - |T|) of a member C are
members of P, so pairwise compatible: C'_1 u C'_2 != [14].  For partners of traces T_1, T_2 with
T_1 u T_2 = C this says that the MISSING sets C^c - A'_1 (size a = |T_1| - 2) and C^c - A'_2 (size
b = |T_2| - 2) intersect.  So the missing-set families of the two traces are cross-intersecting in the
6-set C^c, and  n_2 <= f_{a,b}(n_1) := max { |B| : B cross-intersecting with some family of n_1 a-sets }
(computed exactly by exhaustion; f = C(6, b) when a + b > 6).
All coefficients are scaled to integers; CP-SAT's proven bound is used (status recorded).
Usage: python3 star_q6.py pmin pmax [alphas]"""
import sys, os, math
from fractions import Fraction as Fr
from math import lcm, comb
from itertools import combinations
from ortools.sat.python import cp_model
import trace_bound_general as tg
from star_lagrange import tables
from star_types import HModel, gopt, profiles, gmin_q

r, k, c = 9, 14, 8
M6 = k - c


def f_table(a, b):
    """f[n1] = max number of b-subsets of [6] meeting every member of some family of n1 a-subsets (exhaustive)."""
    As = [frozenset(s) for s in combinations(range(M6), a)]
    Bs = [frozenset(s) for s in combinations(range(M6), b)]
    meet = [sum(1 << j for j, B in enumerate(Bs) if A & B) for A in As]
    full = (1 << len(Bs)) - 1
    okm = [full] * (1 << len(As))
    f = [len(Bs)] + [0] * len(As)
    for mask in range(1, 1 << len(As)):
        low = (mask & -mask).bit_length() - 1
        okm[mask] = okm[mask & (mask - 1)] & meet[low]
        n1 = bin(mask).count('1'); v = okm[mask].bit_count()
        if v > f[n1]: f[n1] = v
    return f


def main():
    pmin, pmax = int(sys.argv[1]), int(sys.argv[2])
    alphas = [Fr(x) for x in (sys.argv[3].split(',') if len(sys.argv) > 3 else ['1/2', '2/3', '3/4', '4/5'])]
    Kz, Ds, Gt = tables(r, k)
    D = Ds[c]; H = HModel(D, c); traces = D['traces']
    GMIN = min(G[n] / n for G in Gt.values() for n in range(1, len(G)))
    import pickle
    cache = f"{os.environ.get('SB_CACHE', '.')}/q6cache_{r}_{k}.pkl"
    if os.path.exists(cache):
        h7, ok7, h8, ok8, prof5 = pickle.load(open(cache, 'rb'))
    else:
        h7, ok7 = H.hmin(q=7); h8, ok8 = H.hmin(q=8)
        prof5 = []
        for q in range(1, 6):
            for prof in profiles(H.types, q):
                if any(a > H.cnt[y] for y, a in prof.items()): continue
                h, ok = H.hmin(prof=prof)
                if h is not None: prof5.append((prof, h, ok))
        pickle.dump((h7, ok7, h8, ok8, prof5), open(cache, 'wb'))
    print(f"h_7 >= {h7} ({'OPT' if ok7 else 'bound'}), h_8 >= {h8} ({'OPT' if ok8 else 'bound'}), g_min = {GMIN}", flush=True)
    print(f"{len(prof5)} profiles with <= 5 traces (all OPT: {all(o for _, _, o in prof5)})", flush=True)
    # cross-intersection tables
    ftab = {}
    for a in range(1, 6):
        for b in range(1, 6):
            if a + b <= M6 and a + b >= 4: ftab[(a, b)] = f_table(a, b)
    conflicts = []
    for i, (T1, c1, Mi) in enumerate(traces):
        for j, (T2, c2, Mj) in enumerate(traces):
            if i < j and (T1 | T2) == D['full'] and (len(T1) - 2) + (len(T2) - 2) <= M6:
                conflicts.append((i, j))
    print(f"{len(conflicts)} conflicting trace pairs; f tables: " +
          '; '.join(f"{ab}: {ft}" for ab, ft in ftab.items()), flush=True)
    worst = None
    for p in range(pmin, pmax + 1):
        target = Fr(2) - Fr(k, p)
        best = None
        for al in alphas:
            be = (1 - al) / (p - 1)
            parts = {}
            # q = 7: alpha h_7 + beta Gmin_7(p) (exact DP, no compatibility); q >= 8: alpha h_8 + (1-alpha) g_min
            g7 = gmin_q(Gt, c, H.types, H.cnt, 7, p - 1)
            parts['q=7'] = al * h7 + be * g7 if g7 is not None else None
            parts['q>=8'] = al * h8 + (1 - al) * GMIN
            # q <= 5
            v5 = None
            for (prof, h, ok) in prof5:
                if v5 is not None and al * h >= v5: continue
                g = gopt(prof, Gt, c, p - 1)
                if g is None: continue
                v = al * h + be * g
                if v5 is None or v < v5: v5 = v
            parts['q<=5'] = v5
            print(f"   p={p} alpha={al}: " + ', '.join(f"{kk}={float(v):.4f}" for kk, v in parts.items() if v is not None) + f" (target {float(target):.4f})", flush=True)
            if min(x for x in parts.values() if x is not None) < target:
                I = min(x for x in parts.values() if x is not None)
                if best is None or I > best[0]: best = (I, al, parts, None)
                continue
            # q = 6: joint model, only needed when the other classes are fine
            v6, opt6, fam = joint6(H, D, Gt, traces, conflicts, ftab, al, be, p)
            parts['q=6'] = v6
            I = min(x for x in parts.values() if x is not None)
            if best is None or I > best[0]: best = (I, al, parts, (opt6, fam))
            if I >= target: break
        I, al, parts, extra = best
        val = p * (2 - I) - k
        worst = val if worst is None else max(worst, val)
        print(f"p={p}: target {float(target):.4f}; alpha={al}: " + ', '.join(f"{kk}={float(v):.4f}" for kk, v in parts.items() if v is not None)
              + f"  => value <= {val} (~{float(val):.4f}) {'OK' if val <= 0 else 'FAIL'}"
              + (f" [q=6 {'OPT' if extra[0] else 'bound'}; argmin traces {extra[1]}]" if extra else ''), flush=True)
    print(f"RESULT U9,14 p in [{pmin},{pmax}]: max value(P) <= {worst} (~{float(worst):.4f}) -> {'HOLDS on this range' if worst <= 0 else 'NOT settled'}")


def joint6(H, D, Gt, traces, conflicts, ftab, al, be, p, tlimit=900):
    kap = D['kap']
    coefs = [al * kap[S] for (S, out, cuts) in H.forcing]
    for (T, c2, M) in traces:
        coefs += [be * g for g in Gt[(c, len(T), c2)] if g]
    L = lcm(*[q.denominator for q in coefs if q], 1)
    md = cp_model.CpModel()
    t = [md.NewBoolVar('') for _ in traces]
    n = [md.NewIntVar(0, M, '') for (T, c2, M) in traces]
    obj = []
    for (S, out, cuts) in H.forcing:
        f = md.NewBoolVar('')
        for j in out: md.AddImplication(t[j], f)
        ors = []
        for x, lst in cuts.items():
            if not lst: ors = None; break
            o = md.NewBoolVar(''); md.AddBoolOr([t[j] for j in lst]).OnlyEnforceIf(o)
            md.AddBoolAnd([t[j].Not() for j in lst]).OnlyEnforceIf(o.Not()); ors.append(o)
        if ors is not None: md.AddBoolOr([o.Not() for o in ors] + [f])
        obj.append(int(al * kap[S] * L) * f)
    gv = []
    for j, (T, c2, M) in enumerate(traces):
        md.Add(n[j] >= t[j]); md.Add(n[j] <= M * t[j])
        tab = [int(be * g * L) for g in Gt[(c, len(T), c2)]]
        g = md.NewIntVar(0, max(tab), ''); md.AddElement(n[j], tab, g); gv.append(g)
    md.Add(sum(t) == 6); md.Add(sum(n) == p - 1)
    for (i, j) in conflicts:
        a, b = len(traces[i][0]) - 2, len(traces[j][0]) - 2
        if (a, b) in ftab:
            ft = ftab[(a, b)]; fv = md.NewIntVar(0, max(ft), ''); md.AddElement(n[i], ft, fv); md.Add(n[j] <= fv)
        else:
            ft = ftab[(b, a)]; fv = md.NewIntVar(0, max(ft), ''); md.AddElement(n[j], ft, fv); md.Add(n[i] <= fv)
    md.Minimize(sum(obj) + sum(gv))
    so = cp_model.CpSolver(); so.parameters.num_workers = 4; so.parameters.max_time_in_seconds = tlimit
    st = so.Solve(md)
    if st == cp_model.INFEASIBLE: return None, True, None
    lb = Fr(math.floor(so.BestObjectiveBound() + 1e-6), L) + al * H.base     # objective is integral
    fam = [(sorted(traces[j][0]), so.Value(n[j])) for j in range(len(traces)) if so.Value(t[j])] if st in (cp_model.OPTIMAL, cp_model.FEASIBLE) else None
    return lb, st == cp_model.OPTIMAL, fam


if __name__ == "__main__":
    main()

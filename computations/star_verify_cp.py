#!/usr/bin/env python3
"""Companion to star_verify.py: the same threshold check, the same cut model of the labelled trace rule
(written in star_verify.py, independent of star_types.HModel), solved by CP-SAT in integers instead of
HiGHS.  Profiles are processed in the reverse order of star_verify.py; every confirmed profile is logged.
merge: python3 star_verify_cp.py merge <highs log> <cp log>  -> checks every required bound is proven.
Usage: python3 star_verify_cp.py run"""
import sys, os, pickle
from fractions import Fraction as Fr
from math import lcm
from ortools.sat.python import cp_model
import star_verify as sv


def hmin_cp(count_rows, tlim):
    md = cp_model.CpModel()
    t = [md.NewBoolVar('') for _ in sv.traces]
    L = lcm(*[sv.kp[S].denominator for S in sv.cand])
    obj = []
    for S in sv.cand:
        f = md.NewBoolVar('')
        cs = {x: md.NewBoolVar('') for x in sv.full - S}
        for j, (T, c2, M) in enumerate(sv.traces):
            if S <= T and len(S) <= sv.rho(c2): md.AddImplication(t[j], f); continue
            for x in sv.full - S:
                if (S <= T and x not in T) or (not S <= T and len(S & T) <= sv.rho(c2) and x in T):
                    md.AddImplication(t[j], cs[x])
        # f >= sum cs - (|xs| - 1)
        md.Add(f >= sum(cs.values()) - (len(cs) - 1))
        obj.append(int(sv.kp[S] * L) * f)
    for (idx, cnt) in count_rows: md.Add(sum(t[j] for j in idx) == cnt)
    md.Minimize(sum(obj))
    so = cp_model.CpSolver(); so.parameters.num_workers = 3; so.parameters.max_time_in_seconds = tlim
    st = so.Solve(md)
    if st == cp_model.INFEASIBLE: return None
    import math
    return Fr(math.floor(so.BestObjectiveBound() + 1e-6), L) + sv.base, st == cp_model.OPTIMAL


def requirements():
    """recompute the required bounds exactly as star_verify.py does."""
    S = os.environ.get('SB_CACHE', '.')
    Gt = pickle.load(open(S + '/G_direct_9_14.pkl', 'rb'))
    types = [t for t in range(3, 8)]
    byt = {t: [j for j, (T, c2, M) in enumerate(sv.traces) if len(T) == t] for t in types}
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
            for _ in range(a): acc = sv.minplus(acc, [None] + Gt[t][1:], m)
        return acc[m]
    need = {}
    for p, (a, b) in sv.ALPHA.items():
        al = Fr(a, b); be = (1 - al) / (p - 1); target = 2 - Fr(sv.k, p)
        for q in range(1, 7):
            for pr in profs(types, q):
                key = tuple(sorted(pr.items())); g = gopt(pr, p - 1)
                if g is None: continue
                v = (target - be * g) / al
                if key not in need or v > need[key]: need[key] = v
    return need, byt


if __name__ == "__main__":
    if sys.argv[1] == 'run':
        need, byt = requirements()
        todo = sorted(((k_, v) for k_, v in need.items() if v > sv.base), key=lambda kv: kv[1])     # reverse order
        print(f"{len(todo)} profiles", flush=True)
        for key, v in todo:
            pr = dict(key); ok = False; res = None
            for tl in (20, 120, 600):
                res = hmin_cp([(byt[t], pr.get(t, 0)) for t in byt], tl)
                if res is None or res[0] >= v: ok = True; break
            print(f"  profile {key}: need {float(v):.4f}, proven h >= {float(res[0]) if res else 'infeasible'} -> {'ok' if ok else 'FAIL'}", flush=True)
    else:
        need, byt = requirements()
        req = {k_ for k_, v in need.items() if v > sv.base}
        okset = set()
        for fn in sys.argv[2:]:
            for line in open(fn):
                if line.strip().startswith('profile') and line.rstrip().endswith('-> ok'):
                    okset.add(eval(line.split('profile ', 1)[1].split(': need')[0]))
        missing = req - okset
        print(f"required {len(req)}, confirmed {len(req & okset)}, missing {len(missing)}")
        for m in sorted(missing)[:20]: print("   missing", m)

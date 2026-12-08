#!/usr/bin/env python3
"""Independent check of twin_bound.py on sunflowers S(t) of U_{r,k}.

Differences from twin_bound.py (deliberately):
- exclusion is computed from the closure directly: x is excluded by C'' iff x notin U_{C''}(S), with
  U_{C''}(S) = cl(S u C''^c) [n C''] evaluated literally (no case formulas (a), (b));
- compatibility is the definition cl(C2^c) not<= C1 in both directions, tested for all pairs (numpy);
- the per-Z minimum is organised by the SET of forced extensions W (2^m subsets); for the others the
  maximum family size is found by CP-SAT (witness variables, exclusion and conflict constraints);
- one representative per orbit of Aut(S(t)) = Sym(T) x Sym([k]-T); orbits of Z are given by
  (|Z n T|, |Z - T|), and the total is the orbit-weighted sum.
Usage: python3 twin_verify.py r k t"""
import sys
from fractions import Fraction as Fr
from itertools import combinations
from math import comb
import numpy as np
from ortools.sat.python import cp_model
from trace_bound_general import Nstar

r, k, t = map(int, sys.argv[1:4])
c = r - 1; FULL = (1 << k) - 1; T = (1 << t) - 1
P = [T | sum(1 << a for a in A) for A in combinations(range(t, k), c - t)]
pc = lambda S: bin(S).count('1')
closed = lambda S: pc(S) <= r - 1 or S == FULL
cl = lambda S: S if closed(S) else FULL
Uc = lambda C, S: cl(S | (FULL & ~C)) & (C if S & C == S else FULL)
def UP(S):
    u = FULL
    for C in P: u &= Uc(C, S)
    return u
blk = lambda S: sum(1 for C in P if C & S == S and C != S)
Ns = {z: Nstar(r, k, z) for z in range(k + 1)}
kap = lambda S: Fr(k - 2 * pc(S), Ns[pc(S)]) * blk(S)
orb = lambda S: (pc(S & T), pc(S & ~T))
# G0 by orbit representatives (and the orbit sizes)
reps = {}
for a in range(t + 1):
    for b in range(k - t + 1):
        S = (1 << a) - 1 | (((1 << b) - 1) << t)
        if 0 < pc(S) and 2 * pc(S) < k and blk(S) and S != FULL:
            reps[(a, b)] = S
size = lambda key: comb(t, key[0]) * comb(k - t, key[1])
G0 = {key: S for key, S in reps.items() if UP(S) == S}
NF = {key: S for key, S in reps.items() if UP(S) != S}
sumw = sum(2 * pc(C) - k for C in P)
base_total = sum(size(key) * Fr(k - 2 * pc(S)) * blk(S) / Ns[pc(S)] for key, S in G0.items())
print(f"U{r},{k} S({t}): value(Thm 12.13) = {sumw - k - base_total}")
# m(S): number of Z in G0 with S = Z u {y}
def m_of(S):
    return sum(1 for y in range(k) if S >> y & 1 and (S & ~(1 << y)) and orb(S & ~(1 << y)) in G0)
pos = np.array([C for C in range(FULL) if closed(C) and 2 * pc(C) > k], dtype=np.int64)
ok = np.ones(len(pos), bool)
for C2 in P:
    D = cl(FULL & ~C2); ok &= (pos & D) != D
pos = pos[ok]
total = Fr(0)
for key, Z in sorted(G0.items()):
    A = Fr(k - 2 * pc(Z)) * blk(Z); NZ = Ns[pc(Z)]
    exts = []
    for y in range(k):
        if Z >> y & 1: continue
        S = Z | (1 << y)
        if 2 * pc(S) < k and blk(S) and orb(S) in NF:
            exts.append((S, UP(S) & ~S))
    if not exts:
        total += size(key) * A / NZ; continue
    cand = [int(C) for C in pos if int(C) & Z == Z and int(C) != Z]
    arr = np.array(cand, dtype=np.int64)
    clc = np.array([cl(FULL & ~C) for C in cand], dtype=np.int64)
    conf = []
    for i in range(len(cand)):
        bad = ((clc & arr[i]) == clc) | ((clc[i] & arr) == clc[i])
        for j in np.nonzero(bad)[0]:
            if j > i: conf.append((i, int(j)))
    best = None
    for msk in range(1 << len(exts)):
        forced = [exts[i] for i in range(len(exts)) if msk >> i & 1]
        free = [exts[i] for i in range(len(exts)) if not msk >> i & 1]
        pen = sum(kap(S) / m_of(S) for (S, X) in forced)
        md = cp_model.CpModel()
        xv = [md.NewBoolVar('') for _ in cand]
        for (i, j) in conf: md.AddBoolOr([xv[i].Not(), xv[j].Not()])
        for (S, X) in free:
            ws = []
            for x in range(k):
                if not (X >> x & 1): continue
                w = md.NewBoolVar(''); ws.append(w)
                for i, C in enumerate(cand):
                    if not (Uc(C, S) >> x & 1): md.AddBoolOr([xv[i].Not(), w.Not()])
            md.AddExactlyOne(ws)
        md.Maximize(sum(xv))
        so = cp_model.CpSolver(); so.parameters.num_workers = 4; so.parameters.max_time_in_seconds = 300
        st = so.Solve(md)
        if st == cp_model.INFEASIBLE: continue
        # a proven UPPER bound on the family size is enough (it can only lower the cost bound)
        nmax = int(so.ObjectiveValue()) if st == cp_model.OPTIMAL else int(so.BestObjectiveBound() + 1e-9)
        if nmax == 0: continue
        cst = A / min(NZ, nmax) + pen
        if best is None or cst < best[0]: best = (cst, nmax, len(forced))
    print(f"  orbit {key} (size {size(key)}): {len(exts)} extensions, min cost {best[0]} (~{float(best[0]):.5f}) "
          f"with {best[2]} forced, |F| <= {best[1]}", flush=True)
    total += size(key) * best[0]
val = sumw - k - total
print(f"RESULT twin bound value <= {val} (~{float(val):.4f})")

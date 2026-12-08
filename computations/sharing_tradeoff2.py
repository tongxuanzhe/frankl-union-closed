#!/usr/bin/env python3
"""Sharing trade-off bound value**(P) (notes Lemma 12.16), witness version, for a pattern P of U_{r,k}.

Setting (Lemma 12.16).  For Z in G0 (fixed point of U_P with w(Z) < 0 and P^Z != {}), the element
e_Z = m_Z v b is used by a family F_Z of DISTINCT positive closed sets C'' > Z with
  (i)   |F_Z| <= N*_Z, P^Z <= F_Z;
  (ii)  for closed S >= Z:  phi_b(S) <= U_{C''}(S) for every C'' in F_Z      (Remark 12.12', Lemma 10.2);
  (iii) cl(C2^c) not<= C'' for every C2 in P                                 (Lemma 12.12).
b pays A_Z / |F_Z| for Z, with A_Z = -w(Z) |P^Z|.  A closed S >= Z with U_P(S) != S is FORCED (a fixed
point of phi_b, charged at least kappa(S) = -w(S)|P^S| / N*_S) unless some witness x in X(S) = U_P(S) - S
is excluded by no C'' in F_Z.  Hence, with Allowed(S, x) = {C'' admissible: C'' does not exclude x}:
  S unforced  =>  F_Z <= Allowed(S, x_S) for some x_S.
Every non-fixed S is ASSIGNED to one Z in G0 with Z < S; only F_Z's effect on S is used (a lower bound).
For a set U of unforced sets assigned to Z:
  |F_Z| <= Nub(U) := min( N*_Z, min_{S in U} n1(S), min_{S != S' in U} n2(S, S') ),
  n1(S) = max_x |Allowed(S,x)|,   n2(S,S') = max_{x,x'} |Allowed(S,x) & Allowed(S',x')|.
So   cost_Z >= min_v [ A_Z / min(v, N*_Z) + sum_{S assigned} kappa(S) - W(v) ],
where v runs over the candidate values and W(v) is the maximum kappa-weight of a clique of the graph on
{S : n1(S) >= v} with edges n2 >= v (U must be such a clique when Nub(U) >= v).
value**(P) <= sum_{C in P} w(C) - k - sum_Z cost_Z.  All counts are integers and costs Fractions.
Usage: python3 sharing_tradeoff2.py  (runs the sunflower table of Prop. 12.14)"""
import sys
from fractions import Fraction as Fr
from itertools import combinations
import numpy as np
from trace_bound_general import Nstar


def popcount(a):
    a = a.astype(np.int64); c = np.zeros(a.shape, np.int64)
    while True:
        nz = a != 0
        if not nz.any(): return c
        c += nz; a = a & (a - 1)


def max_weight_clique(nodes, wt, adj):
    """exact (small graphs): simple branch and bound."""
    best = [Fr(0)]
    order = sorted(nodes, key=lambda v: -wt[v])
    def rec(cur_w, cand):
        if cur_w + sum(wt[v] for v in cand) <= best[0]: return
        if not cand:
            best[0] = max(best[0], cur_w); return
        v = cand[0]
        rec(cur_w + wt[v], [u for u in cand[1:] if u in adj[v]])
        rec(cur_w, cand[1:])
    rec(Fr(0), order)
    return best[0]


def analyse(r, k, P, verbose=True):
    FULL = (1 << k) - 1
    pc = lambda S: bin(S).count('1')
    closed = lambda S: pc(S) <= r - 1 or S == FULL
    cl = lambda S: S if closed(S) else FULL
    Ns = {z: Nstar(r, k, z) for z in range(k)}
    def U(S):
        u = FULL
        for C in P: u &= cl(S | (FULL & ~C)) & (C if S & C == S else FULL)
        return u
    blk = lambda S: sum(1 for C in P if C & S == S and C != S)
    kap = lambda S: Fr(k - 2 * pc(S), Ns[pc(S)]) * blk(S)
    # all relevant sets: proper nonempty subsets of members of P with w < 0
    rel = set()
    for C in P:
        sub = C
        while sub:
            S = sub; sub = (sub - 1) & C
            if S != C and 2 * pc(S) < k: rel.add(S)
    G0 = [S for S in rel if U(S) == S]
    NF = [S for S in rel if U(S) != S]
    G0set = set(G0)
    A = {Z: Fr(-(2 * pc(Z) - k)) * blk(Z) for Z in G0}
    base = {Z: A[Z] / Ns[pc(Z)] for Z in G0}
    val13 = sum(2 * pc(C) - k for C in P) - k - sum(base.values())
    # admissible C'' (positive closed, (iii))
    allpos = np.array([C for C in range(FULL) if closed(C) and 2 * pc(C) > k], dtype=np.int64)
    ok = np.ones(len(allpos), bool)
    for C2 in P:
        D = cl(FULL & ~C2)
        ok &= (allpos & D) != D
    allpos = allpos[ok]; cpos = popcount(allpos)
    # assignment S -> Z (Z in G0, Z < S) maximising base charge, ties by |Z|
    own = {}
    for S in NF:
        best = None; sub = S
        while sub:
            Z = sub; sub = (sub - 1) & S
            if Z != S and Z in G0set:
                key = (base[Z], pc(Z), Z)
                if best is None or key > best: best = key
        if best is not None: own.setdefault(best[2], []).append(S)
    total_cost = Fr(0); rows = []
    for Z in G0:
        Ss = own.get(Z, [])
        if not Ss:
            total_cost += base[Z]; continue
        cand = allpos[(allpos & Z) == Z]; cc = cpos[(allpos & Z) == Z]
        cand_ne = cand != Z
        cand = cand[cand_ne]; cc = cc[cand_ne]
        rh = r - 1 - k + cc
        allow = {}
        for S in Ss:
            s = pc(S); X = U(S) & ~S
            inS = (cand & S) == S
            inter = popcount(cand & S)
            lst = []
            for x in range(k):
                if not (X >> x & 1): continue
                xin = ((cand >> x) & 1) == 1
                # excluded: S<=C'': closed(S u C''^c) (s <= rho) or x not in C''; else: |S&C''| <= rho and x in C''
                excl = np.where(inS, (s <= rh) | ~xin, (inter <= rh) & xin)
                lst.append(~excl)
            allow[S] = lst
        n1 = {S: max(int(a.sum()) for a in allow[S]) for S in Ss}
        n2 = {}
        for S, S2 in combinations(Ss, 2):
            n2[(S, S2)] = n2[(S2, S)] = max(int((a & b).sum()) for a in allow[S] for b in allow[S2])
        NZ = Ns[pc(Z)]
        wt = {S: kap(S) for S in Ss}
        tot = sum(wt.values())
        vals = sorted(set([NZ] + list(n1.values()) + list(n2.values())))
        best = None
        for v in vals:
            nodes = [S for S in Ss if n1[S] >= v]
            adj = {S: set(T for T in nodes if T != S and n2[(S, T)] >= v) for S in nodes}
            W = max_weight_clique(nodes, wt, adj)
            if v == 0: continue
            c = A[Z] / min(v, NZ) + tot - W
            if best is None or c < best[0]: best = (c, v, W)
        # the empty unforced set (all forced, |F| = N*) is covered by v = NZ only if W >= 0: add explicitly
        c0 = A[Z] / NZ + tot
        # and U = {} with full family: cost A/NZ + tot; U nonempty: as above; also v > NZ gives A/NZ + tot - W(v)
        if best is None or c0 < best[0]: best = (c0, NZ, Fr(0))
        total_cost += best[0]
        rows.append((Z, len(Ss), float(base[Z]), float(best[0]), best[1], NZ))
    val16 = sum(2 * pc(C) - k for C in P) - k - total_cost
    if verbose:
        print(f"U{r},{k} |P|={len(P)} |G0|={len(G0)} non-fixed={len(NF)}: value(Thm 12.13) = {val13} (~{float(val13):.4f}); "
              f"value** <= {val16} (~{float(val16):.4f})", flush=True)
        rows.sort(key=lambda t: -(t[3] - t[2]))
        for (Z, m, b0, b1, v, NZ) in rows[:8]:
            print(f"   Z={[i for i in range(k) if Z >> i & 1]} assigned {m}: charge {b0:.4f} -> {b1:.4f} (|F| bound {v} of N* {NZ})")
    return val13, val16


if __name__ == "__main__":
    cases = [(9, 15, 6), (11, 17, 9), (10, 15, 7), (10, 16, 7), (10, 17, 7), (9, 14, 6)]
    if len(sys.argv) > 3: cases = [tuple(map(int, sys.argv[1:4]))]
    for (r, k, t) in cases:
        c = r - 1; T = (1 << t) - 1
        P = [T | sum(1 << a for a in A) for A in combinations(range(t, k), c - t)]
        analyse(r, k, P)

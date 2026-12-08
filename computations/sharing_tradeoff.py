#!/usr/bin/env python3
"""Pilot for plan line B: the sharing trade-off (notes Lemma 12.16) on a given pattern P of a uniform
closure U_{r,k}.

Lemma 12.16.  Let b be a residual with pattern P = P_b, Z in G_b with w(Z) < 0, Z != 0 and P^Z = {C in P :
Z < C} nonempty, e = m_Z v b, and F the family of the sets C of all uses of e.  Then
  (i)   |F| <= N*_Z                                            (Lemma 12.12),
  (ii)  for every closed S >= Z, phi_b(S) <= cl(S u C^c) cap (C if S <= C) for every C in F
        (Remark 12.12': all sharers of e have the same closure above Z; Lemma 10.2 for each sharer),
  (iii) every C in F satisfies cl(C2^c) not<= C for every C2 in P (proof of Lemma 12.12).
Charging the element e the amount -w(Z) |P'^Z| / |F| to each sharer b' (sum = -w(Z) = |w(e)|) gives
    sum ex <= W0 + sum_b [ sum_{C in P_b} w(C) - k - sum_{Z in G_b} -w(Z) |P_b^Z| / |F_Z| ].
So value**(P) = sum w - k - min over admissible (F_Z) of that cost is a valid per-residual quantity, and
value**(P) <= value(P) of Theorem 12.13 (which is the case |F_Z| = N*_Z with no extra forcing).

Lower bound for the min (this program), at the singleton levels only:
  For Z = {i} and a closed S >= Z inside some C in P, not a fixed point of U_P, with X(S) = U_P(S) - S:
  S is a fixed point of U_{P u F} as soon as F excludes every x in X(S).  F avoids this only if
  F <= NE(S, x) = {allowed C'' > Z that do not exclude x} for some x, so S is forced once
  |F| > theta(S) = max_x |NE(S, x)|  (allowed: positive closed C'' > Z satisfying (iii)).
  Each such S is assigned to ONE singleton i in S (fixed rule), so the per-singleton problems separate:
      cost_i(u) = a_i / u + sum_{S assigned to i, theta(S) < u} kappa*(S) |P^S|,   u in [|P^Z|, N*_Z],
  and   cost >= sum_i min_u cost_i(u) + sum_{other Z in G0} -w(Z)|P^Z| / N*_Z.
  Forced S is charged at least -w(S)|P^S|/N*_S (its own sharing is at most N*_S).
Usage: imported (pilot)."""
from fractions import Fraction as Fr
from math import comb
from itertools import combinations
import numpy as np
from trace_bound_general import Nstar


def analyse(r, k, P, assign='T-first', verbose=True):
    FULL = (1 << k) - 1
    pc = lambda S: bin(S).count('1')
    closed = lambda S: pc(S) <= r - 1 or S == FULL
    cl = lambda S: S if closed(S) else FULL
    rho = lambda c: r - 1 - k + c
    Ns = {z: Nstar(r, k, z) for z in range(k)}
    kap = lambda S: Fr(k - 2 * pc(S), Ns[pc(S)]) if (S and 2 * pc(S) < k) else Fr(0)
    def U(S, fam):
        u = FULL
        for C in fam: u &= cl(S | (FULL & ~C)) & (C if S & C == S else FULL)
        return u
    blk = lambda S: sum(1 for C in P if C & S == S and C != S)
    # G0 and baseline (Theorem 12.13 value)
    G0 = [S for S in range(1, FULL) if closed(S) and kap(S) > 0 and blk(S) and U(S, P) == S]
    base_cost = sum(kap(S) * blk(S) for S in G0)
    val13 = sum(2 * pc(C) - k for C in P) - k - base_cost
    # allowed C'' (positive closed, compatible with P in direction (iii))
    pos = np.array([C for C in range(FULL) if closed(C) and 2 * pc(C) > k], dtype=np.int64)
    okc = np.ones(len(pos), bool)
    for C2 in P: okc &= ((FULL & ~C2) & ~pos) != 0          # C2^c (closed) not inside C''
    pos = pos[okc]
    popc = np.vectorize(lambda v: bin(int(v)).count('1'))
    ppos = popc(pos)
    # candidate S per singleton
    G0set = set(G0)
    extra = {}
    for C in P:
        sub = C
        while sub:
            S = sub; sub = (sub - 1) & C
            if S == C or S in extra or S in G0set or kap(S) == 0 or pc(S) < 2: continue
            extra[S] = None
    total_gain = Fr(0); report = []
    singles = [1 << i for i in range(k) if blk(1 << i) and (1 << i) in G0set]
    owner = {}
    for S in extra:
        cands = [z for z in singles if S & z]
        if not cands: continue
        owner[S] = cands[0]
    for z in singles:
        a = kap(z) * blk(z)              # baseline charge = a_i' / N*_1 ... written as kappa(z)*|P^z|
        A = Fr(-(2 - k)) * blk(z)        # -w(Z) |P^Z|
        Ss = [S for S, o in owner.items() if o == z]
        sel = pos[(pos & z) != 0]; psel = ppos[(pos & z) != 0]
        thr = []
        for S in Ss:
            X = U(S, P) & ~S
            th = 0
            Sm = np.int64(S); s = pc(S)
            inS = (sel & Sm) == Sm
            inter = popc(sel & Sm) if len(sel) else np.array([])
            for x in range(k):
                if not (X >> x & 1): continue
                xin = (sel >> x) & 1
                # C'' excludes x:  S<=C'': |S|<=rho(c'') (excludes all) or x not in C'';  S not<=C'': |S&C''|<=rho(c'') and x in C''
                rh = r - 1 - k + psel
                excl = np.where(inS, (s <= rh) | (xin == 0), (inter <= rh) & (xin == 1))
                th = max(th, int((~excl).sum()))
            thr.append((th, kap(S) * blk(S)))
        # minimise A/u + sum_{th < u} cost over u in [blk, N*]
        lo, hi = blk(z), Ns[1]
        pts = sorted(set([lo, hi] + [th + 1 for th, _ in thr if lo <= th + 1 <= hi]))
        best = None
        for u in pts:
            v = A / u + sum(cst for th, cst in thr if th < u)
            if best is None or v < best[0]: best = (v, u)
        gain = best[0] - a
        total_gain += gain
        report.append((z.bit_length() - 1, blk(z), best[1], float(a), float(best[0])))
    val16 = val13 - total_gain
    if verbose:
        print(f"U{r},{k} |P|={len(P)}: value (Thm 12.13) = {val13} (~{float(val13):.4f}); "
              f"sharing trade-off bound value** <= {val16} (~{float(val16):.4f})")
        for (i, bl, u, a, v) in report[:20]:
            print(f"   singleton {i}: |P^Z|={bl} best |F|={u}  charge {a:.4f} -> {v:.4f}")
    return val13, val16

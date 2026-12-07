#!/usr/bin/env python3
"""MaxJ-MK3 for a closure space on Max J = {m_1..m_K}, via an LP with an exact certificate.

Variables f(C) = #{a in L : B(a) = C} for closed C, where B(a) = {l : m_l <= a}.
Known facts (proved in papers/MK3_PAIR_SUM_NOTES.md):
  f(C) >= 1 for every closed C,   f([K]) = 1,
  slack_ij = sum_{C >= {i,j}} f(C) - sum_{C disjoint from {i,j}} f(C)   (= |up m_i|+|up m_j|-n),
  beta-injection rows: for closed C (not empty/full), Z = cl([K]-C), closed Y, C&Z <= Y <= Z:
      sum_{C' >= C, C'&Z <= Y} f(C') - sum_{C'' <= Y} f(C'') <= 0.
Certificate: weights w >= 0 on pairs (sum 1) and y >= 0 on injection rows, exact rationals, with
  h = sum_ij w_ij slack_ij - sum_r y_r row_r  satisfying  h_C <= 0 (C != [K])  and
  h_[K] + sum_{C != [K]} h_C <= 0.
Then sum_ij w_ij slack_ij(f) <= h.f <= 0 for every admissible f, so some pair has slack <= 0.
Usage: python3 lp_cert.py K file_with_BAD_lines
"""
import sys, re
from fractions import Fraction
from itertools import combinations
import numpy as np
from scipy.optimize import linprog
K = int(sys.argv[1]); FULL = (1 << K) - 1
PAIRS = list(combinations(range(K), 2))
def clos(F, S):
    c = FULL
    for T in F:
        if T & S == S: c &= T
    return c
def rows(F):
    idx = {C: n for n, C in enumerate(F)}; m = len(F)
    S = []
    for i, j in PAIRS:
        r = [0] * m
        for C in F:
            if C >> i & 1 and C >> j & 1: r[idx[C]] += 1
            elif not (C >> i & 1) and not (C >> j & 1): r[idx[C]] -= 1
        S.append(r)
    R = []
    for C in F:
        if C in (0, FULL): continue
        Z = clos(F, FULL & ~C)
        for Y in F:
            if (Y & Z) != Y or (C & Z) & ~Y: continue
            r = [0] * m
            for C1 in F:
                if C1 & C == C and (C1 & Z) & ~Y == 0: r[idx[C1]] += 1
            for C2 in F:
                if C2 & Y == C2: r[idx[C2]] -= 1
            if any(r): R.append(r)
    return idx, S, R
def solve(F):
    idx, S, R = rows(F); m = len(F); nv = m + 1
    A = [[-x for x in r] + [1] for r in S] + [r + [0] for r in R]
    b = [0] * len(A)
    bounds = [(1, None)] * m + [(None, 1)]; bounds[idx[FULL]] = (1, 1)
    c = [0] * m + [-1]
    res = linprog(c, A_ub=np.array(A, float), b_ub=np.array(b, float), bounds=bounds, method="highs")
    if res.status != 0: return None, False, (S, R, idx)
    t = -res.fun
    dual = -res.ineqlin.marginals
    w = [Fraction(float(d)).limit_denominator(10**4) for d in dual[:len(S)]]
    y = [Fraction(float(d)).limit_denominator(10**4) for d in dual[len(S):]]
    ok = verify(S, R, idx, w, y)
    return t, ok, (S, R, idx)
def verify(S, R, idx, w, y):
    if any(x < 0 for x in w) or any(x < 0 for x in y): return False
    tot = sum(w)
    if tot <= 0: return False
    m = len(idx); h = [Fraction(0)] * m
    for wi, r in zip(w, S):
        if wi:
            for k in range(m): h[k] += wi * r[k]
    for yi, r in zip(y, R):
        if yi:
            for k in range(m): h[k] -= yi * r[k]
    full = idx[FULL]
    if any(h[k] > 0 for k in range(m) if k != full): return False
    return h[full] + sum(h[k] for k in range(m) if k != full) <= 0
if __name__ == "__main__":
    n = 0; worst = None; nocert = 0; fails = []
    for line in open(sys.argv[2]):
        if not line.startswith("BAD"): continue
        sets = [sum(1 << int(ch) for ch in g) for g in re.findall(r"\{(\d+)\}", line)]
        F = sorted(set(sets) | {0, FULL} | {1 << i for i in range(K)})
        t, ok, _ = solve(F); n += 1
        if t is None or t > 1e-9: fails.append((t, line.strip()))
        elif not ok: nocert += 1; print("NOCERT", t, line.strip())
        if t is not None: worst = t if worst is None else max(worst, t)
        if n % 5000 == 0: print(f"# {n} done, worst max_t so far {worst}, uncertified {nocert}, fails {len(fails)}", flush=True)
    print(f"K={K} configurations={n} worst_max_t={worst} lp_positive_or_unbounded={len(fails)} certified={n - nocert - len(fails)} uncertified={nocert}")
    for t, l in fails[:50]: print("POSITIVE", t, l)

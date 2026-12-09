#!/usr/bin/env python3
"""Adaptive-coupling value V(F) for S_n-symmetric families F = {sets with size in S}.
State (i, wa, wb): prefix length i and the weights of the two prefixes (by symmetry the
optimal value depends only on these). Same recursion as adaptive_coupling.py.
Usage: python3 adaptive_coupling_sym.py n s1,s2,...    (or import sym_value)"""
import sys
from math import comb, log, exp
from functools import lru_cache

def h(u):
    return 0.0 if u <= 0 or u >= 1 else -u * log(u) - (1 - u) * log(1 - u)

def sym_value(n, S, indep=False, greedy=False):
    S = sorted(set(S))
    def cnt(i, w):
        return sum(comb(n - i, s - w) for s in S if s >= w)
    def freq(i, w):
        c = cnt(i, w)
        return sum(comb(n - i - 1, s - w - 1) for s in S if s >= w + 1) / c
    import sys as _s; _s.setrecursionlimit(100000)
    W = {}
    for i in range(n, -1, -1):
        for wa in range(i + 1):
            if cnt(i, wa) == 0: continue
            for wb in range(i + 1):
                if cnt(i, wb) == 0: continue
                if i == n:
                    W[i, wa, wb] = 0.0; continue
                x, y = freq(i, wa), freq(i, wb)
                g = lambda p, q: W.get((i + 1, p, q), 0.0)
                W11, W10, W01, W00 = g(wa+1, wb+1), g(wa+1, wb), g(wa, wb+1), g(wa, wb)
                lo, hi = max(0.0, x + y - 1), min(x, y)
                obj = lambda r: (h(x+y-r) + r*W11 + (x-r)*W10 + (y-r)*W01 + (1-x-y+r)*W00)
                if indep:
                    W[i, wa, wb] = obj(x * y)
                elif greedy:
                    W[i, wa, wb] = obj(min(hi, max(lo, x + y - 0.5)))
                else:
                    L = W11 - W10 - W01 + W00
                    u = 1 / (1 + exp(L)) if L < 700 else 0.0
                    W[i, wa, wb] = obj(min(hi, max(lo, x + y - u)))
    N = cnt(0, 0)
    mf = sum(comb(n - 1, s - 1) for s in S if s >= 1) / N
    return W[0, 0, 0], log(N), mf

if __name__ == "__main__":
    n = int(sys.argv[1]); S = [int(t) for t in sys.argv[2].split(",")]
    V, lnN, mf = sym_value(n, S); Vi, _, _ = sym_value(n, S, indep=True)
    print(f"n={n} maxfreq={mf:.5f} lnN={lnN:.6f} V={V:.6f} V-lnN={V-lnN:.3e} Vind-lnN={Vi-lnN:.3e}")

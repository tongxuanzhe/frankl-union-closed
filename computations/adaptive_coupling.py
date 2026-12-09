#!/usr/bin/env python3
"""Power of the fully adaptive coupling entropy method (PARADIGM_SHIFT.md, Step 2).

For a family F of subsets of [n] (bitmasks) and an element order, sample A and B
coordinate by coordinate: given prefixes a = A_{<i}, b = B_{<i}, the bits (A_i, B_i)
are drawn from ANY 2x2 coupling of Bern(x(a)) and Bern(y(b)), where x(a) is the
conditional frequency of element i among members with prefix a. Then A and B are each
uniform on F, and with Z = A ∪ B,

    H(Z) >= sum_i H(Z_i | A_{<i}, B_{<i}).

V(F) = max over adaptive couplings of the right side (exact DP; the one-step problem
is concave in r = P(A_i=B_i=1), solved in closed form). If F is union-closed then
V(F) <= H(Z) <= ln|F|. The method proves "max frequency >= c" exactly when every family
with max frequency < c has V(F) > ln|F|, for some element order.
V_ind uses r = x*y (independent sampling: Gilmer's method).
"""
from math import log, exp
from functools import lru_cache

def h(u):
    if u <= 0 or u >= 1:
        return 0.0
    return -u * log(u) - (1 - u) * log(1 - u)

def value(F, n, order=None, indep=False):
    order = list(range(n)) if order is None else list(order)
    F = [sum(((s >> e) & 1) << j for j, e in enumerate(order)) for s in F]
    N = len(F)
    # members grouped by prefix at each depth: key (i, prefix) -> list of members
    @lru_cache(maxsize=None)
    def members(i, pre):
        mask = (1 << i) - 1
        return tuple(s for s in F if s & mask == pre)
    @lru_cache(maxsize=None)
    def W(i, a, b):
        if i == n:
            return 0.0
        Ma, Mb = members(i, a), members(i, b)
        x = sum((s >> i) & 1 for s in Ma) / len(Ma)
        y = sum((s >> i) & 1 for s in Mb) / len(Mb)
        a0, a1, b0, b1 = a, a | (1 << i), b, b | (1 << i)
        def C(p, q):  # continuation, only called when both branches have mass
            return W(i + 1, p, q)
        W11 = C(a1, b1) if x > 0 and y > 0 else 0.0
        W10 = C(a1, b0) if x > 0 and y < 1 else 0.0
        W01 = C(a0, b1) if x < 1 and y > 0 else 0.0
        W00 = C(a0, b0) if x < 1 and y < 1 else 0.0
        lo, hi = max(0.0, x + y - 1), min(x, y)
        def obj(r):
            return (h(x + y - r) + r * W11 + (x - r) * W10 + (y - r) * W01
                    + (1 - x - y + r) * W00)
        if indep:
            return obj(x * y)
        L = W11 - W10 - W01 + W00
        u = 1 / (1 + exp(L)) if L < 700 else 0.0
        r = min(hi, max(lo, x + y - u))
        return obj(r)
    return W(0, 0, 0), log(N)

def maxfreq(F, n):
    return max(sum((s >> e) & 1 for s in F) for e in range(n)) / len(F)

def union_closed(F):
    S = set(F)
    return all((a | b) in S for a in F for b in F)


def value2(P, Q, n, indep=False):
    """Adaptive-coupling chain value W(P,Q) for A uniform on P, B uniform on Q
    (families of subsets of [n], bitmasks, identity order)."""
    P, Q = list(P), list(Q)
    @lru_cache(maxsize=None)
    def sub(which, i, pre):
        mask = (1 << i) - 1
        return tuple(s for s in (P if which == 0 else Q) if s & mask == pre)
    @lru_cache(maxsize=None)
    def W(i, a, b):
        if i == n:
            return 0.0
        Ma, Mb = sub(0, i, a), sub(1, i, b)
        x = sum((s >> i) & 1 for s in Ma) / len(Ma)
        y = sum((s >> i) & 1 for s in Mb) / len(Mb)
        a1, b1 = a | (1 << i), b | (1 << i)
        W11 = W(i + 1, a1, b1) if x > 0 and y > 0 else 0.0
        W10 = W(i + 1, a1, b) if x > 0 and y < 1 else 0.0
        W01 = W(i + 1, a, b1) if x < 1 and y > 0 else 0.0
        W00 = W(i + 1, a, b) if x < 1 and y < 1 else 0.0
        lo, hi = max(0.0, x + y - 1), min(x, y)
        L = W11 - W10 - W01 + W00
        u = 1 / (1 + exp(L)) if L < 700 else 0.0
        r = x * y if indep else min(hi, max(lo, x + y - u))
        return (h(x + y - r) + r * W11 + (x - r) * W10 + (y - r) * W01
                + (1 - x - y + r) * W00)
    return W(0, 0, 0)

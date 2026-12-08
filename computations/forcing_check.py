#!/usr/bin/env python3
"""Check for Lemma 13.30 (forcing), notes 13.15.

Lemma 13.30: in every hub design, for every hub set Z and every R subset of Z, with E_R = below(Z) minus below(Z - R),
    N(Z - R) >= 2^|E_R| * #{S in W(Z) : tgt(S) disjoint from R},   W(Z) = {S : below(Z) subset S, tgt(S) subset Z}.
The right-hand count enumerates witnesses directly; N(Z - R) comes from hub_search.fibres and, independently, from the
r = 1 blow-up formula of block_tf_check.py (they must agree). Exact integers.
Usage: python3 forcing_check.py seconds seed"""
import sys, random, time
from hub_search import fibres
from block_tf_check import formula, random_design


def tgt_of(S, tgt, q):
    t = 0
    for x in range(q):
        if S >> x & 1:
            for y in range(x + 1, q):
                if S >> y & 1: t |= tgt[x][y]
    return t


def B(Z, below):
    b = 0; h = 0
    while Z:
        if Z & 1: b |= below[h]
        Z >>= 1; h += 1
    return b


def check(p, q, below, tgt):
    N = fibres(p, q, below, tgt)
    assert N == formula(p, q, below, tgt, 1), "the two fibre computations disagree"
    T = [tgt_of(S, tgt, q) for S in range(1 << q)]
    n = 0
    for Z in range(1 << p):
        bz = B(Z, below); W = [S for S in range(1 << q) if S & bz == bz and T[S] & ~Z == 0]
        R = Z
        while True:                      # all R subset of Z
            E = bz & ~B(Z & ~R, below)
            c = sum(1 for S in W if T[S] & R == 0)
            assert N.get(Z & ~R, 0) >= c << bin(E).count('1'), ("LEMMA 13.30 FAILS", p, q, below, tgt, Z, R)
            n += 1
            if R == 0: break
            R = (R - 1) & Z
    return n


def main():
    secs, seed = float(sys.argv[1]), int(sys.argv[2]); rng = random.Random(seed); t0 = time.time(); d = n = 0
    while time.time() - t0 < secs:
        p = rng.randint(2, 5); q = rng.randint(p, 7)
        below, tgt = random_design(p, q, rng); n += check(p, q, below, tgt); d += 1
    print(f"lemma 13.30: {d} random designs, {n} pairs (Z, R), no failure")


if __name__ == "__main__":
    main()

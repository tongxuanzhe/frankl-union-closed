#!/usr/bin/env python3
"""Checks for Proposition 13.23 (large blocks cannot violate (TF)), notes 13.12.

Hub design D = (p, q, below, tgt) as in hub_search.py. Its r-fold blow-up D_r replaces each atom by r atoms with
the same rules (copies of one atom fire nothing). The proposition's formula is
    N_r(Z) = sum over S with below(Z) subset S, tgt(S) subset Z of (2^r - 1)^{|S \\ below(Z)|}.
Check 1: for random small designs and r = 1, 2, the formula agrees with hub_search.fibres run on the explicit
         blow-up (independent code: it enumerates all atom sets of D_r).
Check 2: for random designs and r = 40 (w = 2^40 - 1, exact integers), every hub-model lattice D_r has a hub lying
         in at most half of its top members, as the proposition asserts.
Usage: python3 block_tf_check.py seconds seed"""
import sys, random, time
from hub_search import fibres, valid


def formula(p, q, below, tgt, r):
    w = 2 ** r - 1; N = {}
    for S in range(1 << q):
        H = 0
        for h in range(p):
            if below[h] & S == below[h]: H |= 1 << h
        t = 0
        for x in range(q):
            if S >> x & 1:
                for y in range(x + 1, q):
                    if S >> y & 1: t |= tgt[x][y]
        if t & ~H: continue
        free = H & ~t; sub = free
        while True:
            Z = t | sub; Bz = 0
            for h in range(p):
                if Z >> h & 1: Bz |= below[h]
            N[Z] = N.get(Z, 0) + w ** bin(S & ~Bz).count('1')
            if sub == 0: break
            sub = (sub - 1) & free
    return N


def blow_up(p, q, below, tgt, r):
    Q = q * r; atom = lambda x, c: x * r + c
    b2 = [0] * p
    for h in range(p):
        for x in range(q):
            if below[h] >> x & 1:
                for c in range(r): b2[h] |= 1 << atom(x, c)
    t2 = [[0] * Q for _ in range(Q)]
    for x in range(q):
        for y in range(q):
            if x != y:
                for c in range(r):
                    for d in range(r): t2[atom(x, c)][atom(y, d)] = tgt[x][y]
    return p, Q, b2, t2


def random_design(p, q, rng):
    while True:
        below = [0] * p
        for x in range(q):
            below[rng.randrange(p)] |= 1 << x
            if rng.random() < 0.2: below[rng.randrange(p)] |= 1 << x
        if not all(below): continue
        tgt = [[0] * q for _ in range(q)]
        for x in range(q):
            for y in range(x + 1, q):
                if rng.random() < 0.7 and not any(below[h] >> x & 1 and below[h] >> y & 1 for h in range(p)):
                    m = 1 << rng.randrange(p)
                    if rng.random() < 0.2: m |= 1 << rng.randrange(p)
                    tgt[x][y] = tgt[y][x] = m
        if valid(p, q, below, tgt): return below, tgt


def minfreq(p, N):
    Nmax = max(N.values()); A = [Z for Z, v in N.items() if v == Nmax]
    return min(sum(1 for Z in A if Z >> h & 1) / len(A) for h in range(p)), len(A)


def main():
    secs, seed = float(sys.argv[1]), int(sys.argv[2]); rng = random.Random(seed); t0 = time.time()
    c1 = c2 = 0; worst = 0.0
    while time.time() - t0 < secs:
        p = rng.randint(2, 4); q = rng.randint(p, 5)
        below, tgt = random_design(p, q, rng)
        for r in (1, 2):
            if q * r > 10: continue
            Nf = formula(p, q, below, tgt, r); Nb = fibres(*blow_up(p, q, below, tgt, r))
            assert Nf == Nb, ("formula disagrees with the explicit blow-up", p, q, below, tgt, r)
            c1 += 1
        p = rng.randint(3, 7); q = rng.randint(p, 9)
        below, tgt = random_design(p, q, rng)
        f, a = minfreq(p, formula(p, q, below, tgt, 40))
        assert f <= 0.5, ("PROPOSITION FAILS", p, q, below, tgt)
        worst = max(worst, f); c2 += 1
    print(f"check 1 (formula = explicit blow-up): {c1} designs agree")
    print(f"check 2 (r = 40: some hub in at most half the top members): {c2} designs, largest min-frequency {worst:.4f}")


if __name__ == "__main__":
    main()

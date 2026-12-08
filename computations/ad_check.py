#!/usr/bin/env python3
"""Checks for Lemma 13.27 (the AD inequality for hub fibres) and Corollary 13.28 (the transitive ceiling), notes 13.14.

Lemma 13.27: in every hub design, for all hub sets Z1, Z2,
    N(Z1) N(Z2) <= N(Z1 & Z2) * 2^(q - |below(Z1 | Z2)|).
Corollary 13.28: if a group transitive on the hubs acts on the design, every hub set Z satisfies
    N(Z)^2 <= N_max 2^(q (1 - |Z|/k)^2),  i.e.  N(Z)^(2k^2) <= N_max^(k^2) 2^(q (k - |Z|)^2)   (exact integer test);
for a top member this is N_max <= 2^(q (1 - |Z|/k)^2).
Fibres are computed twice, by hub_search.fibres and by block_tf_check.formula with r = 1 (different code), and must
agree. Designs: random general designs (shared atoms, set-valued rules) for the lemma; random translation-invariant
designs on Z_k (private atoms plus one shared-atom orbit) and the Singer designs q = 2, 3 for the corollary.
Usage: python3 ad_check.py seconds seed"""
import sys, random, time
from hub_search import fibres
from block_tf_check import formula, random_design


def below_of(Z, below):
    b = 0; h = 0
    while Z:
        if Z & 1: b |= below[h]
        Z >>= 1; h += 1
    return b


def check_lemma(p, q, below, tgt):
    N = fibres(p, q, below, tgt)
    assert N == formula(p, q, below, tgt, 1), "the two fibre computations disagree"
    keys = list(range(1 << p)); n = 0
    for Z1 in keys:
        a = N.get(Z1, 0)
        if not a: continue
        for Z2 in keys:
            b = N.get(Z2, 0)
            if not b: continue
            free = q - bin(below_of(Z1 | Z2, below)).count('1')
            assert a * b <= N.get(Z1 & Z2, 0) << free, ("LEMMA 13.27 FAILS", p, q, below, tgt, Z1, Z2)
            n += 1
    return n, N


def check_ceiling(k, q, below, tgt, circ=True):
    _, N = check_lemma(k, q, below, tgt)
    Nmax = max(N.values()); rot1 = lambda Z: ((Z << 1) | (Z >> (k - 1))) & ((1 << k) - 1)
    if circ: assert all(N.get(rot1(Z), 0) == v for Z, v in N.items()), "design not translation invariant"
    big = 0
    for Z, v in N.items():
        s = bin(Z).count('1')
        # general form: N(Z)^2 <= N_max 2^(q (1 - s/k)^2); for top members it reads N_max <= 2^(q (1 - s/k)^2)
        assert v ** (2 * k * k) <= Nmax ** (k * k) * 2 ** (q * (k - s) ** 2), ("COROLLARY 13.28 FAILS", k, q, below, tgt, Z)
        if v == Nmax: big = max(big, s)
    return Nmax, big


def circulant(k, rng):
    """Hubs Z_k; atom a (a < k) private to hub a; optionally a second orbit of atoms k + a below hubs a and a + c.
    The pair of atoms (o1, a), (o2, a + d) fires a + Phi(o1, o2, d) (a mask of offsets); invariant under translation."""
    two = rng.random() < 0.5; c = rng.randrange(1, k); r = 2 if two else 1; q = r * k
    below = [0] * k
    for a in range(k):
        below[a] |= 1 << a
        if two: below[a] |= 1 << (k + a); below[(a + c) % k] |= 1 << (k + a)
    rot = lambda m, s: sum(1 << ((h + s) % k) for h in range(k) if m >> h & 1)
    Phi = {}
    tgt = [[0] * q for _ in range(q)]
    for o1 in range(r):
        for o2 in range(r):
            for d in range(k):
                if (o1, d) == (o2, 0): continue
                key = (o1, o2, d); back = (o2, o1, (-d) % k)
                if back in Phi: m = rot(Phi[back], d)          # Phi(o1,o2,d) = Phi(o2,o1,-d) + d
                else:
                    m = 0
                    if rng.random() < 0.8:
                        for _ in range(rng.randint(1, 2)): m |= 1 << rng.randrange(k)
                Phi[key] = m
    for o1 in range(r):
        for o2 in range(r):
            for a in range(k):
                for d in range(k):
                    x, y = o1 * k + a, o2 * k + (a + d) % k
                    if x == y: continue
                    if any(below[h] >> x & 1 and below[h] >> y & 1 for h in range(k)): continue
                    tgt[x][y] = rot(Phi[(o1, o2, d)], a)
    for x in range(q):
        for y in range(q):
            if tgt[x][y] != tgt[y][x]: tgt[x][y] = tgt[y][x] = tgt[x][y] | tgt[y][x]   # self-paired offsets
    return q, below, tgt


def singer(qq):
    B = {2: [0, 1, 3], 3: [0, 1, 3, 9]}[qq]; p = qq * qq + qq + 1
    line = {}
    for t in range(p):
        L = frozenset((b + t) % p for b in B)
        for a in L:
            for b in L:
                if a != b: line[(a, b)] = t
    below = [1 << g for g in range(p)]
    tgt = [[(1 << line[(a, b)]) if a != b else 0 for b in range(p)] for a in range(p)]
    return p, below, tgt


def main():
    secs, seed = float(sys.argv[1]), int(sys.argv[2]); rng = random.Random(seed); t0 = time.time()
    for qq in (2, 3):
        p, below, tgt = singer(qq); Nm, _ = check_ceiling(p, p, below, tgt)
        print(f"Singer q={qq}: p={p}, N_max={Nm}: lemma and ceiling hold")
    d1 = pairs = d2 = nonempty = 0
    while time.time() - t0 < secs:
        p = rng.randint(2, 5); q = rng.randint(p, 7)
        below, tgt = random_design(p, q, rng); n, _ = check_lemma(p, q, below, tgt); d1 += 1; pairs += n
        k = rng.randint(3, 6); q, below, tgt = circulant(k, rng)
        if q > 12: continue
        _, big = check_ceiling(k, q, below, tgt); d2 += 1; nonempty += big > 0
    print(f"lemma 13.27: {d1} random designs, {pairs} pairs (Z1, Z2), no failure")
    print(f"corollary 13.28: {d2} translation-invariant designs ({nonempty} with a non-empty top member), no failure")


if __name__ == "__main__":
    main()

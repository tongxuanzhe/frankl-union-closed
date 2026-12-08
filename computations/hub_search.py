#!/usr/bin/env python3
"""Search for counterexamples to H1 / H1'' / V3m (notes 13.5, 13.8) in the hub model of notes 13.10.

Hub model (p hubs, q atoms):
  - hub h lies above a non-empty set below(h) of atoms; every atom lies below some hub;
  - collapse rules: the join of two atoms x, y lies above every hub in tgt(x, y) (a set of hubs). The rules
    never fire inside one below(h), since that would put one hub below another.
The lattice is the closure system on hubs + atoms. Its closed sets are the pairs (Z, S), with Z a set of
hubs and S a set of atoms, such that below(Z) ⊆ S and tgt(S) ⊆ Z, where tgt(S) is the union of
tgt(x, y) over pairs in S. Its join-irreducibles are the atoms (J0) and the hubs (M = Max J). So
    N(Z) = #{S : below(Z) ⊆ S, tgt(S) ⊆ Z}.
In this model T_x = {h : x in below(h)}. H1 fails iff the top family covers every hub. Every hub has atoms
below it, so then H1'' and V3m fail as well. (TF) fails if every hub lies in more than half of the top
members, and then Theorem 13.7 gives Frankl counterexamples.

Objective: (number of hubs covered by the top family + best fibre ratio of an uncovered hub) / p.
Success criterion (predefined): score 1 (H1 fails), or a (TF) violation. Found designs are printed and
should be rechecked with gadget_lattices.py --design. Stop: time budget.
Usage: python3 hub_search.py p q seconds seed"""
import sys, random, time


def fibres(p, q, below, tgt):
    """below[h]: atom mask; tgt[x][y]: hub mask (symmetric). Returns dict Z -> N(Z)."""
    full = 1 << q
    T = [0] * full                      # T[S] = tgt(S)
    for S in range(1, full):
        x = (S & -S).bit_length() - 1; R = S & (S - 1)
        t = T[R]; row = tgt[x]; r = R
        while r:
            y = (r & -r).bit_length() - 1; t |= row[y]; r &= r - 1
        T[S] = t
    N = {}
    for S in range(full):
        H = 0
        for h in range(p):
            if below[h] & S == below[h]: H |= 1 << h
        t = T[S]
        if t & ~H: continue
        free = H & ~t; sub = free
        while True:
            Z = t | sub; N[Z] = N.get(Z, 0) + 1
            if sub == 0: break
            sub = (sub - 1) & free
    return N


def score(p, N):
    Nmax = max(N.values()); A = [Z for Z, v in N.items() if v == Nmax]
    cov = 0
    for Z in A: cov |= Z
    ncov = bin(cov).count('1')
    tie = 0.0
    for h in range(p):
        if not cov >> h & 1:
            tie = max(tie, max((v for Z, v in N.items() if Z >> h & 1), default=0) / Nmax)
    tf = all(2 * sum(1 for Z in A if Z >> h & 1) > len(A) for h in range(p))
    return (ncov + (tie if ncov < p else 0)) / p, ncov, tf, Nmax, N.get(0, 0), len(A), sum(N.values())


def valid(p, q, below, tgt):
    for h in range(p):
        b = below[h]; r = b
        while r:
            x = (r & -r).bit_length() - 1; r &= r - 1
            if any(tgt[x][y] for y in range(q) if b >> y & 1): return False
    cov = 0
    for h in range(p): cov |= below[h]
    return cov == (1 << q) - 1 and all(below)


def random_design(p, q, rng):
    while True:
        below = [0] * p
        for x in range(q): below[rng.randrange(p)] |= 1 << x
        if all(below): break
    tgt = [[0] * q for _ in range(q)]
    for x in range(q):
        for y in range(x + 1, q):
            if rng.random() < 0.6 and not any(below[h] >> x & 1 and below[h] >> y & 1 for h in range(p)):
                t = 1 << rng.randrange(p); tgt[x][y] = tgt[y][x] = t
    return below, tgt


def mutate(p, q, d, rng):
    below = list(d[0]); tgt = [list(r) for r in d[1]]
    if rng.random() < 0.85:
        x, y = rng.sample(range(q), 2)
        tgt[x][y] ^= 1 << rng.randrange(p); tgt[y][x] = tgt[x][y]
    else:
        x = rng.randrange(q); h = rng.randrange(p)
        below[h] ^= 1 << x
    return below, tgt


def main():
    p, q, secs, seed = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4])
    rng = random.Random(seed); t0 = time.time(); best = None; evals = 0
    while time.time() - t0 < secs:
        d = random_design(p, q, rng); cur = None
        for it in range(2000):
            nd = mutate(p, q, d, rng) if cur is not None else d
            if not valid(p, q, *nd): continue
            res = score(p, fibres(p, q, *nd)); evals += 1
            if cur is None or res[0] >= cur:
                cur = res[0]; d = nd
                if res[1] == p or res[2]:
                    print("FOUND", "H1 fails" if res[1] == p else "", "TF fails" if res[2] else "", res, "design", nd, flush=True)
                if best is None or res[0] > best:
                    best = res[0]
                    print(f"[{time.time()-t0:.0f}s, {evals} evals] score {res[0]:.4f}: covered {res[1]}/{p}, Nmax={res[3]}, "
                          f"N(empty)={res[4]}, |A|={res[5]}, n={res[6]}", flush=True)
    print(f"done: {evals} evaluations; best {best}")


if __name__ == "__main__":
    main()

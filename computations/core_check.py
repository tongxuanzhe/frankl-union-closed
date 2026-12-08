#!/usr/bin/env python3
"""Independent check of the core lemma (notes Theorem 13.15) and of Conjecture K2 (notes 13.9) on random
lattices, given as closure families from h1_search.py. Program 2 of 2: the exhaustive check for n <= 14 is
in enum_tropical.cpp. This program shares no code with it.

For every top member Z it computes core(Z) by the iteration Y <- cl(U_{x in F_Z} B(m_Y v gamma(x))) from
Y = empty. It then asserts that every m_Y v gamma(x) lies in F_Y, and counts violations of
J0 n down(m_Z) <= down(m_Y). It also counts top families that are not closed under intersection
(Conjecture Int), and tallies (|Max J0|, #{u in Max J0 : T_u meets the top family}).
Usage: python3 core_check.py k q seconds seed [antichain]"""
import sys, random, time
import h1_search as H


def lattice(fam, g):
    fam = list(fam)
    full = (1 << g) - 1
    def cl(S):
        out = full
        for X in fam:
            if X & S == S: out &= X
        return out
    cands = {cl(1 << p) for p in range(g)}
    J = [X for X in cands if cl(H.sum_inner(X, cands)) != X]
    MJ = sorted(X for X in J if not any(Y != X and X & Y == X for Y in J))
    J0 = [X for X in J if X not in MJ]
    return fam, cl, J, MJ, J0


def analyse(fam, g):
    fam, cl, J, MJ, J0 = lattice(fam, g)
    k = len(MJ)
    if k < 2 or not J0: return None
    Bf = lambda X: sum(1 << i for i, m in enumerate(MJ) if m & X == m)
    F = {}
    for X in fam: F.setdefault(Bf(X), []).append(X)
    N = {Z: len(v) for Z, v in F.items()}
    Nmax = max(N.values()); A = [Z for Z in N if N[Z] == Nmax]
    mZ = lambda Z: cl(sum_m(Z, MJ))
    gam = lambda X: cl(sum(j for j in J0 if j & X == j))
    U = [u for u in J0 if not any(w != u and u & w == u for w in J0)]
    T = {u: [i for i, m in enumerate(MJ) if u & m == u] for u in U}
    hit = 0
    for Z in A: hit |= Z
    nhit = sum(1 for u in U if any(hit >> i & 1 for i in T[u]))
    res = {'nhit': nhit, 'U': len(U), 'J0': len(J0), 'n': len(fam), 'k': k}
    # cores
    bad = 0
    for Z in A:
        Y = 0
        while True:
            S = 0
            for x in F[Z]: S |= Bf(cl(mZ(Y) | gam(x)))
            Y2 = Bf(cl(sum_m(S, MJ))) if S else 0
            if Y2 == Y: break
            Y = Y2
        # every image in F_Y?
        for x in F[Z]: assert Bf(cl(mZ(Y) | gam(x))) == Y
        D = [u for u in J0 if u & mZ(Z) == u]
        if any(u & mZ(Y) != u for u in D): bad += 1
    res['K1bad'] = bad
    # Conjecture Int (notes 13.9): the top family is closed under intersection
    Aset = set(A)
    res['notInt'] = int(any((Z & W) not in Aset for Z in A for W in A))
    return res


def sum_m(Z, MJ):
    s = 0
    for i, m in enumerate(MJ):
        if Z >> i & 1: s |= m
    return s


def main():
    k, q, secs, seed = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4])
    H.ANTICHAIN = len(sys.argv) > 5 and sys.argv[5] == 'antichain'
    rng = random.Random(seed); g = k + q; t0 = time.time(); cnt = 0; dist = {}; k1 = 0; nint = 0
    while time.time() - t0 < secs:
        d = H.random_design(k, q, rng)
        r = analyse(H.closed_family(g, *d), g)
        if r is None or r['J0'] < 3: continue
        cnt += 1; k1 += r['K1bad']; nint += r['notInt']
        key = (r['U'], r['nhit']); dist[key] = dist.get(key, 0) + 1
        if r['nhit'] >= 2 and dist[key] <= 2: print('nhit', r, d, flush=True)
    print('lattices', cnt, 'K1 violations', k1, 'top family not intersection-closed', nint, 'dist (|U|, #hit)', sorted(dist.items()))


if __name__ == '__main__':
    main()

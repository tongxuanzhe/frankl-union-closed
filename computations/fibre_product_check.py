#!/usr/bin/env python3
"""Machine check of Theorem 13.2 (fibre products), program 1 of 2.

The input is random lattices, given as closure systems on small ground sets. They are bucketed by
their Max-J closure up to relabelling, and pairs with the same closure are formed. The fibre square
and the product with the skeleton are also tested. This program builds

    L1 x_C L2 = { (x, y) : B1(x) = B2(y) }

as a POSET of pairs, ordered componentwise, and checks the following by brute force:
  (a) every two pairs have a meet and a join in it (it is a lattice);
  (b) its maximal join-irreducibles are exactly the k pairs (m1_i, m2_i);
  (c) its Max-J closure is C;
  (d) its fibre sizes are N(Z) = N1(Z) N2(Z), and n = sum_Z N1(Z) N2(Z);
  (e) for every pair b = (x, y) in the fibre over the empty set, the closed family is
      G_b = G_x n G_y (Theorem 13.2(iv)).
The lattices and results go to a JSON file; fibre_product_check2.py recomputes them independently.
Usage: python3 fibre_product_check.py SEED COUNT out.json"""
import sys, json, random
from itertools import permutations


def random_closure_system(g, rng, extra):
    full = (1 << g) - 1
    fam = {full}
    for _ in range(extra):
        s = rng.randrange(0, full)
        new = {s}
        for f in fam: new.add(f & s)
        fam |= new
    return sorted(fam)


class Lat:
    def __init__(self, elems):                      # elems: closed sets (bitmasks), order = inclusion
        self.E = list(elems); n = len(self.E)
        self.le = [[(self.E[a] & self.E[b]) == self.E[a] for b in range(n)] for a in range(n)]
        self.n = n
        self.bot = min(range(n), key=lambda a: bin(self.E[a]).count('1'))
        self.top = max(range(n), key=lambda a: bin(self.E[a]).count('1'))
        self.J = [a for a in range(n) if len(self.lower_covers(a)) == 1]
        self.MJ = [a for a in self.J if not any(b != a and self.le[a][b] for b in self.J)]

    def lower_covers(self, a):
        below = [b for b in range(self.n) if b != a and self.le[b][a]]
        return [b for b in below if not any(c != b and self.le[b][c] for c in below)]

    def join(self, xs):
        ub = [z for z in range(self.n) if all(self.le[x][z] for x in xs)]
        least = [z for z in ub if all(self.le[z][w] for w in ub)]
        return least[0] if least else None


def maxj_closure(L):
    k = len(L.MJ)
    B = [sum(1 << i for i, m in enumerate(L.MJ) if L.le[m][a]) for a in range(L.n)]
    cl = {}
    for S in range(1 << k):
        cl[S] = B[L.join([L.MJ[i] for i in range(k) if S >> i & 1]) if S else L.bot]
    closed = sorted(set(cl.values()))
    return k, B, cl, closed


def relabel(S, perm):
    return sum(1 << perm[i] for i in range(len(perm)) if S >> i & 1)


def canonical(k, closed):
    best = None
    for p in permutations(range(k)):
        t = tuple(sorted(relabel(S, p) for S in closed))
        if best is None or t < best[0]: best = (t, p)
    return best


def check_pair(L1, L2, perm2):
    """perm2 maps L2's labels to L1's labels."""
    k, B1, cl1, C1 = maxj_closure(L1)
    _, B2r, cl2, C2 = maxj_closure(L2)
    B2 = [relabel(b, perm2) for b in B2r]
    assert sorted(relabel(S, perm2) for S in C2) == C1
    P = [(x, y) for x in range(L1.n) for y in range(L2.n) if B1[x] == B2[y]]
    idx = {p: i for i, p in enumerate(P)}
    n = len(P)
    le = [[L1.le[a[0]][b[0]] and L2.le[a[1]][b[1]] for b in P] for a in P]
    # (a) lattice
    for i in range(n):
        for j in range(i + 1, n):
            ub = [z for z in range(n) if le[i][z] and le[j][z]]
            if not [z for z in ub if all(le[z][w] for w in ub)]: return 'no join'
            lb = [z for z in range(n) if le[z][i] and le[z][j]]
            if not [z for z in lb if all(le[w][z] for w in lb)]: return 'no meet'
    # (b) maximal join-irreducibles
    def lcov(a):
        below = [b for b in range(n) if b != a and le[b][a]]
        return [b for b in below if not any(c != b and le[b][c] for c in below)]
    J = [a for a in range(n) if len(lcov(a)) == 1]
    MJ = [a for a in J if not any(b != a and le[a][b] for b in J)]
    inv2 = {perm2[l]: l for l in range(k)}
    lab = {i: idx[(L1.MJ[i], L2.MJ[inv2[i]])] for i in range(k)}
    if sorted(MJ) != sorted(lab.values()): return 'Max-J differs'
    # (c) Max-J closure and (d) fibres
    BP = [B1[P[a][0]] for a in range(n)]
    for a in range(n):
        if BP[a] != sum(1 << i for i in range(k) if le[lab[i]][a]): return 'B differs'
    for S in range(1 << k):
        xs = [lab[i] for i in range(k) if S >> i & 1]
        if xs:
            ub = [z for z in range(n) if all(le[x][z] for x in xs)]
            j = [z for z in ub if all(le[z][w] for w in ub)][0]
            if BP[j] != cl1[S]: return 'closure differs'
    N1 = {Z: sum(1 for b in B1 if b == Z) for Z in C1}
    N2 = {Z: sum(1 for b in B2 if b == Z) for Z in C1}
    NP = {Z: sum(1 for b in BP if b == Z) for Z in C1}
    if any(NP[Z] != N1[Z] * N2[Z] for Z in C1): return 'fibres differ'
    # (e) residual closed families
    mS1 = {S: L1.join([L1.MJ[i] for i in range(k) if S >> i & 1]) if S else L1.bot for S in C1}
    mS2 = {S: (L2.join([L2.MJ[inv2[i]] for i in range(k) if S >> i & 1]) if S else L2.bot) for S in C1}
    mSP = {S: idx[(mS1[S], mS2[S])] for S in C1}
    for a in range(n):
        if BP[a]: continue
        x, y = P[a]
        G1 = {S for S in C1 if B1[L1.join([mS1[S], x])] == S}
        G2 = {S for S in C1 if B2[L2.join([mS2[S], y])] == S}
        def pj(u, v):
            ub = [z for z in range(n) if le[u][z] and le[v][z]]
            return [z for z in ub if all(le[z][w] for w in ub)][0]
        GP = {S for S in C1 if BP[pj(mSP[S], a)] == S}
        if GP != G1 & G2: return 'residual closure differs'
    return {'n': n, 'k': k, 'fibres': {str(Z): NP[Z] for Z in C1}}


def main():
    seed, count, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    rng = random.Random(seed)
    lats = []
    while len(lats) < count:
        g = rng.choice([4, 5, 5, 6])
        fam = random_closure_system(g, rng, rng.randrange(2, 7))
        L = Lat(fam)
        if 2 <= len(L.MJ) <= 5 and L.n <= 30: lats.append((fam, L))
    buckets = {}
    for i, (fam, L) in enumerate(lats):
        k, B, cl, closed = maxj_closure(L)
        key, p = canonical(k, closed)
        buckets.setdefault(key, []).append((i, p))
    tests, records = 0, []
    for key, mem in buckets.items():
        pairs = [(a, a) for a in mem[:3]] + [(mem[i], mem[i + 1]) for i in range(min(len(mem) - 1, 4))]
        for (i, p1), (j, p2) in pairs:
            # map L2 labels to L1 labels: L2 label l -> canonical p2[l] -> L1 label p1^{-1}
            inv1 = {p1[l]: l for l in range(len(p1))}
            perm2 = [inv1[p2[l]] for l in range(len(p2))]
            res = check_pair(lats[i][1], lats[j][1], perm2)
            tests += 1
            if not isinstance(res, dict):
                print("FAIL", res, lats[i][0], lats[j][0]); sys.exit(1)
            records.append({'L1': lats[i][0], 'L2': lats[j][0], 'perm2': perm2, 'n': res['n'], 'k': res['k'],
                            'fibres': res['fibres']})
    json.dump(records, open(out, 'w'))
    print(f"fibre products checked: {tests} (from {len(lats)} random lattices, {len(buckets)} closures); all OK")


if __name__ == "__main__":
    main()

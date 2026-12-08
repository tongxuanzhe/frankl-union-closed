#!/usr/bin/env python3
"""Structured search for counterexamples to H1'' / V3m (notes 13.8), with many non-maximal join-irreducibles.

A lattice is described on a ground set of k "top" points plus q "low" points:
  - each low point lies below a nonempty set of top points, and low points may be ordered among
    themselves (a poset in which the top points are maximal);
  - Horn rules (premise set -> point) model collapse: a join of low points may climb above a top point.
The closed sets are the down-sets closed under the rules. The lattice is the family of closed sets.
Its join-irreducibles, maximal join-irreducibles and fibres are then computed from that family
(not from the design), exactly as in tropical_climb.py.

Measured:
  H1''  : some l with J0 below m_l lies in no top-family member.
  V3m   : some u, maximal in J0, has every l with u <= m_l missed by the top family.
          V3m implies H1''.
  score : min over u maximal in J0 of max_{l : u <= m_l} max_{Z ni l} N(Z) / Nmax.
          V3m fails iff score = 1.
Also reported: TF (a top family with every point in more than half of its members), which would
give a Frankl counterexample by Theorem 13.7.
Success criterion (predefined): score = 1 (V3m fails; recheck H1''), or TF violated. Stop: time budget.
Mode 'antichain': the low points form an antichain (all atoms, the simplest "cycle" regime of 13.8), and rules
are collapses of two or three low points, or of a top point and a low point, onto a top point.
Usage: python3 h1_search.py k q seconds seed [antichain]"""
import sys, random, time


def closed_family(g, below, rules):
    """below[p] = mask of points that must be present when p is (down-closure). rules: (premise mask, point)."""
    def close(S):
        while True:
            T = S
            for p in range(g):
                if T >> p & 1: T |= below[p]
            for prem, c in rules:
                if T & prem == prem: T |= 1 << c | below[c]
            if T == S: return S
            S = T
    return {close(S) for S in range(1 << g)}


def analyse(fam, g):
    fam = list(fam)
    def cl(S):
        out = (1 << g) - 1
        for X in fam:
            if X & S == S: out &= X
        return out
    cands = {cl(1 << p) for p in range(g)}
    J = [X for X in cands if cl(0 | sum_inner(X, cands)) != X]
    MJ = [X for X in J if not any(Y != X and X & Y == X for Y in J)]
    J0 = [X for X in J if X not in MJ]
    k = len(MJ)
    if k < 2 or not J0: return None
    N = {}
    for X in fam:
        B = sum(1 << i for i, m in enumerate(MJ) if m & X == m)
        N[B] = N.get(B, 0) + 1
    Nmax = max(N.values())
    hit = 0
    for Z, v in N.items():
        if v == Nmax: hit |= Z
    A = [Z for Z, v in N.items() if v == Nmax]
    best_l = {i: max((v for Z, v in N.items() if Z >> i & 1), default=0) / Nmax for i in range(k)}
    maxJ0 = [u for u in J0 if not any(w != u and u & w == u for w in J0)]
    score = 1.0
    h1pp = False
    for u in maxJ0:
        Tu = [i for i, m in enumerate(MJ) if u & m == u]
        score = min(score, max(best_l[i] for i in Tu))
    for u in J0:
        for i, m in enumerate(MJ):
            if u & m == u and not hit >> i & 1: h1pp = True
    tf = all(2 * sum(1 for Z in A if Z >> i & 1) > len(A) for i in range(k))
    T = [i for i, m in enumerate(MJ) if any(u & m == u for u in J0)]
    h1score = min(best_l[i] for i in T); h1mean = sum(best_l[i] for i in T) / len(T)
    return score, h1pp, tf, k, len(J0), len(fam), N, Nmax, h1score, h1mean


def sum_inner(X, cands):
    inner = 0
    for Y in cands:
        if Y != X and Y & X == Y: inner |= Y
    return inner


ANTICHAIN = False


def random_design(k, q, rng):
    g = k + q
    below = [0] * g
    for p in range(k, g):                      # low point p below some top points
        tops = [t for t in range(k) if rng.random() < 0.35] or [rng.randrange(k)]
        for t in tops: below[t] |= 1 << p
    for p in range(k, g):                      # order among low points
        for r in range(k, g):
            if not ANTICHAIN and p != r and rng.random() < 0.12 and not (below[p] >> r & 1): below[r] |= 1 << p
    # transitive closure
    for _ in range(g):
        for p in range(g):
            m = below[p]
            for r in range(g):
                if m >> r & 1: below[p] |= below[r]
    for p in range(g):
        if below[p] >> p & 1: below[p] &= ~(1 << p)          # break accidental cycles
    rules = []
    for _ in range(rng.randrange(1, 2 * q + 2)):
        rules.append(random_rule(k, q, rng))
    return below, rules


def random_rule(k, q, rng):
    g = k + q
    if ANTICHAIN and rng.random() < 0.5:            # (top point, low point) -> top point: collapse of m_l v u
        return ((1 << rng.randrange(k)) | (1 << rng.randrange(k, g)), rng.randrange(k))
    prem = sum(1 << p for p in rng.sample(range(k, g), min(q, rng.choice([2, 2, 3]))))
    return (prem, rng.randrange(k) if ANTICHAIN else rng.randrange(g))


def mutate(design, k, q, rng):
    below, rules = list(design[0]), list(design[1])
    g = k + q
    r = rng.random()
    if r < 0.5 and rules:
        rules.pop(rng.randrange(len(rules)))
    if r >= 0.3:
        rules.append(random_rule(k, q, rng))
    return below, rules


def main():
    global ANTICHAIN
    k, q, secs, seed = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4])
    ANTICHAIN = len(sys.argv) > 5 and sys.argv[5] == 'antichain'

    rng = random.Random(seed); g = k + q
    t0 = time.time(); best = None; evals = 0; restarts = 0
    while time.time() - t0 < secs:
        restarts += 1
        d = random_design(k, q, rng); cur = None
        for it in range(150):
            nd = mutate(d, k, q, rng) if cur else d
            res = analyse(closed_family(g, *nd), g); evals += 1
            if res is None: continue
            if res[4] < 3: continue                 # only lattices with |J0| >= 3 (|J0| = 1 is proved)
            sc = (res[8], res[9], res[0])
            if cur is None or sc >= cur:
                cur = sc; d = nd
                if res[0] >= 1.0 or res[2] or not res[1]:
                    print("FOUND score=%.3f h1pp=%s tf=%s" % (res[0], res[1], res[2]), "k=%d |J0|=%d n=%d" % res[3:6],
                          "design", nd, flush=True)
                if best is None or sc > best[0]:
                    best = (sc, res)
                    print(f"[{time.time()-t0:.0f}s, {evals} evals] best H1'' score {res[8]:.4f} (mean {res[9]:.3f}), V3m score {res[0]:.4f} k={res[3]} |J0|={res[4]} n={res[5]} "
                          f"top fibres {sorted(res[6].values(), reverse=True)[:5]}", flush=True)
    print(f"done: {evals} evaluations, {restarts} restarts; best {best[0] if best else None}")


if __name__ == "__main__":
    main()

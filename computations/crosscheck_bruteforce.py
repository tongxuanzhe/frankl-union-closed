#!/usr/bin/env python3
"""Independent brute-force cross-check of enum_lattices.cpp for small sizes.

Shares no code and no method with the C++ enumerator (no nauty, no
join-irreducible extension lemma):

  * every finite poset has a natural labelling (a linear extension), so every
    lattice with n elements is  {bot} + P + {top}  where P is the transitive
    closure of a DAG on {0..n-3} whose edges all go from smaller to larger
    labels;
  * we enumerate all such DAGs, take transitive closures, keep those for which
    bot + P + top is a lattice, and reduce up to isomorphism by brute force
    over all permutations of P;
  * for each lattice we recompute |up u| for join-irreducible u and evaluate
    Frankl / MK3 / MaxJ-MK3 with exact integer arithmetic.

Usage:  python3 crosscheck_bruteforce.py 8      (n = 9 takes a few minutes)
"""
import sys
from itertools import permutations, combinations


def closure(m, edges):
    """transitive closure: lt[i] = bitmask of j with i < j"""
    lt = [0] * m
    for (i, j) in edges:
        lt[i] |= 1 << j
    for i in range(m - 1, -1, -1):  # labels are a linear extension
        acc = lt[i]
        t = lt[i]
        while t:
            j = (t & -t).bit_length() - 1
            t &= t - 1
            acc |= lt[j]
        lt[i] = acc
    return tuple(lt)


def build_lattice(m, lt):
    """elements 0..m-1 = P, m = bot, m+1 = top.  return up-sets (incl. self)."""
    n = m + 2
    up = [0] * n
    for i in range(m):
        up[i] = lt[i] | (1 << i) | (1 << (m + 1))
    up[m] = (1 << n) - 1
    up[m + 1] = 1 << (m + 1)
    return up


def is_lattice(up):
    n = len(up)
    for x in range(n):
        for y in range(x + 1, n):
            M = up[x] & up[y]
            # need a least element in M: an element z in M with up[z] == M
            ok = False
            t = M
            while t:
                z = (t & -t).bit_length() - 1
                t &= t - 1
                if up[z] == M:
                    ok = True
                    break
            if not ok:
                return False
    return True  # finite join-semilattice with bottom => lattice


def canon(m, lt):
    best = None
    for perm in permutations(range(m)):
        # relabel i -> perm[i]
        rel = sorted((perm[i], perm[j]) for i in range(m) for j in range(m) if lt[i] >> j & 1)
        key = tuple(rel)
        if best is None or key < best:
            best = key
    return best


def join_irreducibles(up):
    n = len(up)
    down = [0] * n
    for x in range(n):
        for y in range(n):
            if up[x] >> y & 1:
                down[y] |= 1 << x
    J = []
    for x in range(n):
        D = down[x] & ~(1 << x)
        if D == 0:
            continue  # bottom
        covers = [y for y in range(n) if D >> y & 1 and (up[y] & D) == (1 << y)]
        if len(covers) == 1:
            J.append(x)
    return J


def evaluate(up):
    n = len(up)
    J = join_irreducibles(up)
    sz = {u: bin(up[u]).count("1") for u in J}
    res = {}
    res["frankl"] = min(sz.values()) * 2 <= n
    if len(J) >= 2:
        best = min(sz[u] + sz[v] for u, v in combinations(J, 2))
        res["mk3_slack"] = best - n
        maxJ = [u for u in J if not any(v != u and (up[u] >> v & 1) for v in J)]
        if len(maxJ) >= 2:
            res["maxJ_ok"] = min(sz[u] + sz[v] for u, v in combinations(maxJ, 2)) <= n
    return res


def main():
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    print("# n lattices frankl_fail mk3_fail mk3_tight mk3_max_slack maxJ_fail")
    print(1, 1, 0, 0, 0, "-", 0)
    print(2, 1, 0, 0, 0, "-", 0)
    for n in range(3, N + 1):
        m = n - 2
        pairs = [(i, j) for i in range(m) for j in range(i + 1, m)]
        seen_closures = set()
        classes = set()
        stats = dict(cnt=0, ff=0, mf=0, mt=0, ms=-10**9, xf=0)
        for mask in range(1 << len(pairs)):
            edges = [pairs[k] for k in range(len(pairs)) if mask >> k & 1]
            lt = closure(m, edges)
            if lt in seen_closures:
                continue
            seen_closures.add(lt)
            up = build_lattice(m, lt)
            if not is_lattice(up):
                continue
            c = canon(m, lt)
            if c in classes:
                continue
            classes.add(c)
            r = evaluate(up)
            stats["cnt"] += 1
            if not r["frankl"]:
                stats["ff"] += 1
            if "mk3_slack" in r:
                s = r["mk3_slack"]
                stats["ms"] = max(stats["ms"], s)
                stats["mt"] += (s == 0)
                stats["mf"] += (s > 0)
            if r.get("maxJ_ok") is False:
                stats["xf"] += 1
        print(n, stats["cnt"], stats["ff"], stats["mf"], stats["mt"], stats["ms"], stats["xf"])
        sys.stdout.flush()


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Machine check of Theorem 13.2 (fibre products), program 2 of 2. It shares no code with
fibre_product_check.py.

Each lattice is rewritten as a closure system on its own join-irreducibles. For x in L the closed set
is X(x) = {j in J : j <= x}. The two closure systems are then amalgamated along the maximal
join-irreducibles. The ground set is M + J0(L1) + J0(L2). A set is closed iff its trace on
M + J0(L1) is closed in L1 and its trace on M + J0(L2) is closed in L2 (so both traces have the same
part on M). The program checks that:
  - this family is intersection-closed and contains the ground set (so it is a lattice);
  - its join-irreducibles, computed set-theoretically, have exactly the k labels of M as maximal
    elements;
  - |up m_i| for each label, n, and the fibre sizes agree with the JSON file of program 1.
Usage: python3 fibre_product_check2.py in.json"""
import sys, json


def as_closure_on_J(fam):
    """fam: closed sets of some ground set (a lattice under inclusion). Returns (J list, closed sets on J)."""
    fam = sorted(set(fam))
    def lower_covers(X):
        below = [Y for Y in fam if Y != X and Y & X == Y]
        return [Y for Y in below if not any(Z != Y and Z & Y == Y and Z & X == Z for Z in below)]
    J = [X for X in fam if len(lower_covers(X)) == 1]
    trace = lambda X: frozenset(i for i, j in enumerate(J) if j & X == j)
    return J, [trace(X) for X in fam]


def main():
    recs = json.load(open(sys.argv[1]))
    for r in recs:
        side = []
        for fam, perm in ((r['L1'], None), (r['L2'], r['perm2'])):
            J, cs = as_closure_on_J(fam)
            # maximal join-irreducibles: j not strictly below another j'
            M = [i for i, j in enumerate(J) if not any(i2 != i and j & J[i2] == j for i2 in range(len(J)))]
            M.sort(key=lambda i: J[i])
            # label of the a-th maximal one; for L2 use perm2 (L2 label -> L1 label).
            # Labels in program 1 follow the order of the closed sets as elements, i.e. sorted bitmasks.
            lab = {M[a]: (a if perm is None else perm[a]) for a in range(len(M))}
            side.append((J, cs, M, lab))
        (J1, cs1, M1, lab1), (J2, cs2, M2, lab2) = side
        k = len(M1)
        assert k == r['k'] and len(M2) == k
        # amalgamated ground set: ('m', label), ('a', i) for J0 of L1, ('b', i) for J0 of L2
        def key1(X):
            return (frozenset(lab1[i] for i in X if i in lab1), frozenset(i for i in X if i not in lab1))
        def key2(X):
            return (frozenset(lab2[i] for i in X if i in lab2), frozenset(i for i in X if i not in lab2))
        fam = set()
        for X in cs1:
            mx, ax = key1(X)
            for Y in cs2:
                my, by = key2(Y)
                if mx == my:
                    fam.add(frozenset([('m', l) for l in mx] + [('a', i) for i in ax] + [('b', i) for i in by]))
        fam = list(fam)
        ground = frozenset().union(*fam)
        assert ground in fam
        fs = set(fam)
        for A in fam:
            for B in fam:
                assert (A & B) in fs, "not intersection-closed"
        # join-irreducibles of the closure system: closed X that is not the closure of the union of
        # the closed sets strictly below it
        def closure(S):
            out = ground
            for A in fam:
                if S <= A: out = out & A
            return out
        Jp = []
        for X in fam:
            below = [A for A in fam if A < X]
            U = frozenset().union(*below) if below else frozenset()
            if closure(U) != X: Jp.append(X)
        MJp = [X for X in Jp if not any(X < Y for Y in Jp)]
        labs = {}
        for X in MJp:
            ms = [l for (t, l) in X if t == 'm']
            gen = [l for l in ms if closure(frozenset([('m', l)])) == X]
            assert len(gen) == 1, "maximal join-irreducible is not a label"
            labs[gen[0]] = X
        assert sorted(labs) == list(range(k)), "maximal join-irreducibles are not the k labels"
        n = len(fam)
        assert n == r['n'], f"n differs: {n} vs {r['n']}"
        fib = {}
        for X in fam:
            Bm = sum(1 << l for l in range(k) if labs[l] <= X)
            fib[Bm] = fib.get(Bm, 0) + 1
        assert {str(Z): v for Z, v in fib.items()} == r['fibres'], "fibres differ"
    print(f"{len(recs)} fibre products recomputed as amalgamated closure systems; all agree")


if __name__ == "__main__":
    main()

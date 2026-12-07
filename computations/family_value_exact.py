#!/usr/bin/env python3
"""Exact value(P) of one pattern P for the collapse-charging criterion (notes Theorem 10.3), uniform
closure U_{r,k}.  value(P) = sum_{C in P} w(C) - k - min_G sum_{Z in G} c'_P(Z), the minimum over
intersection-closed G containing P (and [k]) such that for every closed S some Z in G has
S <= Z <= U_P(S), where U_P(S) = cap_{C in P} ( cl(S u C^c) cap (C if S <= C else [k]) ).

Every admissible G contains G0 = <P> u {S : U_P(S) = S}, and costs are >= 0, so min_G >= cost(G0).
If G0 (closed under intersection) is itself admissible, value(P) = sum w - k - cost(G0) EXACTLY.
Prints: compatibility check, admissibility of G0, and the exact value (or a lower-bound statement).
Usage: python3 family_value_exact.py r k [ekr] hexset hexset ...   (sets as hex bitmasks; ekr: denominators N*_Z of Lemma 10.6)"""
import sys
from fractions import Fraction as Fr
from math import comb


def run(r, k, P, ekr=False):
    FULL = (1 << k) - 1
    pc = lambda S: bin(S).count('1')
    closed = lambda S: pc(S) <= r - 1 or S == FULL
    cl = lambda S: S if closed(S) else FULL
    w = lambda S: 2 * pc(S) - k
    pos = [S for S in range(FULL) if closed(S) and w(S) > 0]
    assert all(C in pos for C in P), "P must consist of positive closed sets"
    for C in P:
        for C2 in P:
            if C != C2: assert cl(FULL & ~C2) & ~C and cl(FULL & ~C) & ~C2, "incompatible pair"
    N = {}
    def kappa(Z):
        if Z == 0 or w(Z) >= 0: return Fr(0)
        if Z not in N:
            if ekr:       # Lemma 10.6: uses of one element form a compatible family above Z (EKR per layer)
                from trace_bound_general import Nstar
                N[Z] = Nstar(r, k, pc(Z))
            else:
                N[Z] = sum(1 for C in pos if C & Z == Z and C != Z)
        return Fr(-w(Z), N[Z])
    def U(S):
        u = FULL
        for C in P:
            u &= cl(S | (FULL & ~C)) & (C if S & C == S else FULL)
        return u
    G = set(P) | {FULL}
    for S in range(FULL + 1):
        if closed(S) and U(S) == S: G.add(S)
    ch = True
    while ch:                                         # intersection closure
        ch = False
        for A in list(G):
            for B in list(G):
                if A & B not in G: G.add(A & B); ch = True
    adm = all(any(Z & S == S and Z & ~U(S) == 0 for Z in G) for S in range(FULL + 1) if closed(S))
    cost = sum(kappa(Z) * sum(1 for C in P if C & Z == Z and C != Z) for Z in G)
    val = sum(w(C) for C in P) - k - cost
    print(f"U{r},{k}: |P| = {len(P)}, |G0| = {len(G)}, G0 admissible: {adm}, "
          f"{'value(P) =' if adm else 'value(P) <='} {val} (= {float(val):.6f})")
    return adm, val


if __name__ == "__main__":
    r, k = int(sys.argv[1]), int(sys.argv[2])
    ekr = sys.argv[3] == 'ekr'
    run(r, k, [int(h, 16) for h in sys.argv[3 + ekr:]], ekr)

#!/usr/bin/env python3
"""Twin bound (notes Lemma 12.16 + Lemma 12.17) for a pattern P of a uniform closure U_{r,k}.

Lemma 12.17 (twin lemma).  Let Z in G_b, F_Z the family of the sets of all uses of e_Z = m_Z v b
(Lemma 12.12), y a point with S = Z u {y} closed, U_P(S) != S, X(S) = U_P(S) - S.  If S is NOT in G_b, then
some x in X(S) (a witness) satisfies, for every C'' in F_Z (rho(c) = r - 1 - k + c):
   (a) y in C''                       =>  |S| > rho(|C''|)  and  x in C'';
   (b) y not in C'', |Z| <= rho(|C''|) =>  x not in C''.
Proof: for S >= Z, phi_b(S) <= U_P(S) and phi_b(S) <= U_{C''}(S) for every C'' in F_Z (Remark 12.12',
Lemma 10.2 for the sharer owning C'').  U_{C''}(S) = cl(S u C''^c) [n C'' if S <= C''], and S u C''^c is
closed iff |S n C''| <= rho(|C''|).  If y in C'' (S <= C''): either |S| <= rho and U_{C''}(S) = S, or
U_{C''}(S) = C'', which excludes every x not in C''.  If y not in C'' then S n C'' = Z: either |Z| <= rho and
U_{C''}(S) = S u C''^c, which excludes every x in C'' - S, or U_{C''}(S) = [k].  If every x in X(S) were
excluded by some C'', phi_b(S) = S (phi_b is extensive), i.e. S in G_b.  QED

Bound.  Theorem 12.13's accounting with the exact denominators |F_Z| (Lemma 12.16) gives
   value(P) <= sum_C w(C) - k - sum_{Z in G0} A_Z/|F_Z| - sum_{S forced, S notin G0} kappa(S),
A_Z = -w(Z)|P^Z|, kappa(S) = -w(S)|P^S| / N*_S.  Let E(S) = {Z in G0 : S = Z u {y}} (m(S) = |E(S)|).
If F_Z admits no witness for S then S is forced, so  sum_S kappa(S)[S forced] >= sum_Z sum_{S: Z in E(S)}
kappa(S)/m(S) [F_Z admits no witness for S].  Hence the minimum splits over Z:
   cost_Z = min over STRUCTURES sigma (for each such S: forced, or a witness x in X(S)) of
            A_Z / min(N*_Z, Nmax(Z, sigma)) + sum_{S forced in sigma} kappa(S)/m(S),
Nmax(Z, sigma) = max size of a pairwise compatible family of admissible C'' > Z (positive, closed, (iii) of
Lemma 12.12) obeying (a), (b) for every witnessed S.  Compatibility of C1, C2 (both containing Z): C1 u C2
!= [k] when complements are closed; the conflict graph is checked to be a matching (C1, C2 complementary
in [k] - Z), and then Nmax = #admissible - #(conflict pairs with both ends admissible), exactly.
All counts are integers, costs Fractions.
Usage: python3 twin_bound.py r k t   (sunflower S(t))   |   imported: analyse(r, k, P)"""
import sys
from fractions import Fraction as Fr
from itertools import combinations, product
from trace_bound_general import Nstar


def analyse(r, k, P, verbose=True, tlimit_structs=10 ** 6):
    FULL = (1 << k) - 1
    pc = lambda S: bin(S).count('1')
    closed = lambda S: pc(S) <= r - 1 or S == FULL
    cl = lambda S: S if closed(S) else FULL
    rho = lambda c: r - 1 - k + c
    Ns = {z: Nstar(r, k, z) for z in range(k + 1)}
    def U(S):
        u = FULL
        for C in P: u &= cl(S | (FULL & ~C)) & (C if S & C == S else FULL)
        return u
    blk = lambda S: sum(1 for C in P if C & S == S and C != S)
    kap = lambda S: Fr(k - 2 * pc(S), Ns[pc(S)]) * blk(S)
    rel = set()
    for C in P:
        sub = C
        while sub:
            S = sub; sub = (sub - 1) & C
            if S != C and 2 * pc(S) < k: rel.add(S)
    G0 = sorted(S for S in rel if U(S) == S)
    G0set = set(G0)
    A = {Z: Fr(k - 2 * pc(Z)) * blk(Z) for Z in G0}
    base = {Z: A[Z] / Ns[pc(Z)] for Z in G0}
    sumw = sum(2 * pc(C) - k for C in P)
    val13 = sumw - k - sum(base.values())
    # one-point extensions S = Z u {y} that are relevant (closed, w<0, P^S nonempty, not fixed)
    ext = {}       # Z -> list of (S, y, X)
    mS = {}
    for Z in G0:
        for y in range(k):
            if Z >> y & 1: continue
            S = Z | (1 << y)
            if S not in rel or S in G0set: continue
            ext.setdefault(Z, []).append((S, y, U(S) & ~S))
            mS[S] = mS.get(S, 0) + 1
    pos = [C for C in range(FULL) if closed(C) and 2 * pc(C) > k]
    pos = [C for C in pos if all(cl(FULL & ~C2) & C != cl(FULL & ~C2) for C2 in P)]      # (iii)
    total = Fr(0); rows = []; cache = {}
    for Z in G0:
        if Z not in ext:
            total += base[Z]; continue
        cand = [C for C in pos if C & Z == Z and C != Z]
        # conflict graph: C1 u C2 = FULL ; must be a matching for the exact count
        idx = {C: i for i, C in enumerate(cand)}
        partner = {}
        for C in cand:
            D = (FULL & ~C) | Z
            for C2 in ([D] if D in idx else []):
                partner[C] = C2
        # verify: no other conflicts (C1 u C2 = FULL implies C1 n C2 = Z when sizes force it)
        for C in cand:
            need = FULL & ~C
            # any C2 >= need u Z conflicts; count them
            cnt = sum(1 for C2 in cand if C2 & need == need)
            assert cnt == (1 if C in partner else 0), "conflict graph is not a matching"
        # order: matched pairs first (i, i + H), then unmatched
        pairs = []; seen = set()
        for C in cand:
            if C in partner and C not in seen:
                pairs.append((C, partner[C])); seen.add(C); seen.add(partner[C])
        H = len(pairs)
        order = [a for a, b in pairs] + [b for a, b in pairs] + [C for C in cand if C not in seen]
        lowmask = (1 << H) - 1
        def bits(pred):
            v = 0
            for i, C in enumerate(order):
                if pred(C): v |= 1 << i
            return v
        ALL = (1 << len(order)) - 1
        opts = []
        for (S, y, X) in ext[Z]:
            o = [(None, Fr(kap(S), mS[S]))]
            for x in range(k):
                if not (X >> x & 1): continue
                def ok(C, y=y, x=x, S=S):
                    c = pc(C)
                    if C >> y & 1: return pc(S) > rho(c) and (C >> x & 1) == 1
                    if pc(Z) <= rho(c): return (C >> x & 1) == 0
                    return True
                o.append((bits(ok), Fr(0)))
            opts.append(o)
        NZ = Ns[pc(Z)]
        nstruct = 1
        for o in opts: nstruct *= len(o)
        if nstruct > tlimit_structs: raise RuntimeError(f"too many structures {nstruct}")
        best = None
        for choice in product(*opts):
            m = ALL; pen = Fr(0)
            for (msk, p) in choice:
                if msk is None: pen += p
                else: m &= msk
            nmax = m.bit_count() - ((m & lowmask) & (m >> H)).bit_count()
            if nmax == 0: continue
            c = A[Z] / min(NZ, nmax) + pen
            if best is None or c < best[0]: best = (c, nmax, sum(1 for (msk, p) in choice if msk is None))
        total += best[0]
        rows.append((Z, float(base[Z]), float(best[0]), best[1], NZ, best[2], len(opts)))
    val17 = sumw - k - total
    if verbose:
        print(f"U{r},{k} |P|={len(P)} |G0|={len(G0)}: value(Thm 12.13) = {val13} (~{float(val13):.4f});  "
              f"twin bound value <= {val17} (~{float(val17):.4f})", flush=True)
        seen_t = set()
        for (Z, b0, b1, nm, NZ, nf, ne) in rows:
            key = (round(b0, 9), round(b1, 9), nm, nf, ne)
            if key in seen_t: continue
            seen_t.add(key)
            print(f"   Z={[i for i in range(k) if Z >> i & 1]}: {ne} extensions, optimum forces {nf}; |F| <= {nm} (N* {NZ}); "
                  f"charge {b0:.5f} -> {b1:.5f}")
    return val13, val17


if __name__ == "__main__":
    r, k, t = map(int, sys.argv[1:4])
    c = r - 1; T = (1 << t) - 1
    P = [T | sum(1 << a for a in A) for A in combinations(range(t, k), c - t)]
    analyse(r, k, P)

#!/usr/bin/env python3
"""Closure spaces on [k] (empty set and all singletons closed) = the possible
closure spaces cl(S) = {l : m_l <= join of m_s, s in S} induced on the maximal
join-irreducibles m_1..m_k of a lattice.  Lists, up to isomorphism, those for
which the T-criterion of Cor. 2.11 (papers/MK3_PAIR_SUM_NOTES.md) fails for
EVERY pair.  Usage: python3 bad_closures.py k   (k <= 5 is instant)
"""
import sys
from itertools import permutations, combinations
k=int(sys.argv[1]); FULL=(1<<k)-1
subs=[s for s in range(1,FULL) if bin(s).count('1')>=2]
subs.sort()
fam={0,FULL}|{1<<i for i in range(k)}
res=[]
def closure(F,S):
    c=FULL
    for T in F:
        if T&S==S: c&=T
    return c
def check(F):
    for i,j in combinations(range(k),2):
        T=FULL & ~closure(F,(1<<i)|(1<<j))
        c=closure(F,T) if T else 0
        if not (c>>i&1) and not (c>>j&1): return True
    return False
def rec(idx,F):
    if idx==len(subs):
        if not check(F): res.append(frozenset(F))
        return
    S=subs[idx]
    rec(idx+1,F)
    if all(((S&T) in F) or (S&T)==S for T in F):
        F.add(S); rec(idx+1,F); F.discard(S)
rec(0,set(fam))
def canon(F):
    best=None
    for p in permutations(range(k)):
        G=tuple(sorted(sum(1<<p[i] for i in range(k) if S>>i&1) for S in F))
        if best is None or G<best: best=G
    return best
cls={canon(F) for F in res}
print(f"k={k}: closure spaces failing the T-criterion for every pair: {len(res)} labelled, {len(cls)} up to isomorphism")
for G in sorted(cls, key=len):
    flats=[S for S in G if 0<bin(S).count('1')<k and bin(S).count('1')>=2]
    print("  proper closed sets of size>=2:", [sorted(i for i in range(k) if S>>i&1) for S in flats])

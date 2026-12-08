#!/usr/bin/env python3
"""Notes 13.13: the Q-equivariant translation-invariant rule tau(a, b) = (a+b)/2 + c|a-b| on F_p (p = 3 mod 4,
|x| = the one of +-x that is a square). For each prime p < 60 and each c it reports when T = Q u {0} or N u {0} is
closed, how many outside points are free for T, and N(T) (independent sets of the free graph) against N(empty) = p + 1.
Result: T is closed only for c = +-1/2, where tau is the Paley tournament (each pair fires one of its own endpoints),
and then no outside point is free.
Usage: python3 paley_rules_scan.py"""
import sys
from functools import lru_cache
def primes(a,b): return [p for p in range(a,b) if p>2 and all(p%d for d in range(2,int(p**.5)+1))]
def count_indep(adj, verts):
    # number of independent sets in graph (adjacency bitmasks over indices of verts)
    n=len(verts); memo={}
    def rec(mask):
        if mask==0: return 1
        if mask in memo: return memo[mask]
        v=(mask&-mask).bit_length()-1
        r=rec(mask&~(1<<v))+rec(mask&~(1<<v)&~adj[v]); memo[mask]=r; return r
    return rec((1<<n)-1)
for p in primes(7,60):
    if p%4!=3: continue
    inv2=(p+1)//2
    Q={x*x%p for x in range(1,p)}; NR=set(range(1,p))-Q
    ab=lambda x: x if x in Q else (-x)%p
    for c in range(p):
        tau=lambda a,b: ((a+b)*inv2 + c*ab((b-a)%p))%p
        for name,T in (('Q',Q|{0}),('N',NR|{0})):
            if any(tau(a,b) not in T for a in T for b in T if a<b): continue
            out=[y for y in range(p) if y not in T]
            allowed=[y for y in out if all(tau(y,t) in T for t in T)]
            adj=[0]*len(allowed)
            for i,y in enumerate(allowed):
                for j,z in enumerate(allowed):
                    if i!=j and tau(y,z) not in T: adj[i]|=1<<j
            NT=count_indep(adj,allowed)
            print(f"p={p} c={c} T={name}∪0 closed; allowed {len(allowed)}/{len(out)}; N(T)={NT}; N(empty)={p+1}; ratio {NT/(p+1):.3f}")

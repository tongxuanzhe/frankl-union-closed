#!/usr/bin/env python3
# Fixed piecewise rule phi on classes d = 1..H:
#   [1,a1] -> 0, [a1+1,s-1] -> d, [s,g] -> s, (g,H] -> e(d) with e in {0,d} (flag top0)
# SAT over T, X (0 in X): every pair of S = T u X fires into T, |T| >= m, |X| >= r.
# Usage: fixphi_sat.py k m r [smax [s-list a1-list glo ghi]]  -> scans templates, prints up to 3 SAT ones
# (each re-verified by direct enumeration of all pairs).
import sys, itertools
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver
k,m,r=map(int,sys.argv[1:4]); H=(k-1)//2
smax=int(sys.argv[4]) if len(sys.argv)>4 else 12
SL=[int(v) for v in sys.argv[5].split(',')] if len(sys.argv)>5 else None
A1L=[int(v) for v in sys.argv[6].split(',')] if len(sys.argv)>6 else None
GLO,GHI=(int(sys.argv[7]),int(sys.argv[8])) if len(sys.argv)>8 else (0,10**9)
def phi_of(a1,s,g,top0):
    ph={}
    for d in range(1,H+1):
        if d<=a1: ph[d]=0
        elif d<s: ph[d]=d
        elif d<=g: ph[d]=s
        else: ph[d]=0 if top0 else d
    return ph
def solve(ph):
    pool=IDPool(); t=[pool.id(('t',i)) for i in range(k)]; x=[pool.id(('x',i)) for i in range(k)]; sv=[pool.id(('s',i)) for i in range(k)]
    cl=[]
    for i in range(k): cl+=[[-t[i],-x[i]],[-sv[i],t[i],x[i]],[-t[i],sv[i]],[-x[i],sv[i]]]
    for d in range(1,H+1):
        for a in range(k): cl.append([-sv[a],-sv[(a+d)%k],t[(a+ph[d])%k]])
    cl.append([x[0]])
    for lits,b in ((t,m),(x,r)): cl+=CardEnc.atleast(lits=lits,bound=b,vpool=pool,encoding=EncType.seqcounter).clauses
    with Solver(name='cadical195',bootstrap_with=cl) as S:
        if not S.solve(): return None
        M=set(l for l in S.get_model() if l>0)
    return {i for i in range(k) if t[i] in M},{i for i in range(k) if x[i] in M}
found=0
for s in (SL or range(2,smax+1)):
  for a1 in (A1L or range(0,s)):
    for g in range(max(s,GLO),min(H,GHI)+1):
      for top0 in (0,1):
        ph=phi_of(a1,s,g,top0); res=solve(ph)
        if res:
            T,X=res; Sset=T|X
            full=dict(ph); full.update({k-d:(ph[d]-d)%k for d in range(1,H+1)})
            assert all((a+full[(b-a)%k])%k in T for a in Sset for b in Sset if a!=b)
            print(f"k={k} m={m} r={r} SAT template a1={a1} s={s} g={g} top={'0' if top0 else 'd'} |T|={len(T)} |X|={len(X)}")
            print("  T=",sorted(T)); print("  X=",sorted(X)); sys.stdout.flush(); found+=1
            if found>=3: sys.exit(0)
print(f"k={k} m={m} r={r}: no template with s<={smax} works")

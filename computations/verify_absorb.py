#!/usr/bin/env python3
# Independent verification of a jointly absorbable set X for a closed T in Z_k (complete translation-invariant rule).
# 1. For each d = 1..H pick phi(d) = least c such that every pair {a, a+d} inside S = T u X fires a + c into T.
# 2. Define phi on all nonzero differences by phi(-d) = phi(d) - d (complete, translation-invariant).
# 3. Re-check directly: every unordered pair {a, b} inside S fires a + phi(b - a) mod k, which must lie in T;
#    also check the firing is symmetric (a + phi(b-a) == b + phi(a-b) mod k).
# Usage: verify_absorb.py k "T-list" "X-list"
import sys
k=int(sys.argv[1]); T=set(int(t)%k for t in sys.argv[2].split(',') if t); X=set(int(t)%k for t in sys.argv[3].split(',') if t)
assert not (T & X); H=(k-1)//2; S=T|X
phi={}
for d in range(1,H+1):
    for c in range(k):
        if all((a+c)%k in T for a in S if (a+d)%k in S): phi[d]=c; break
    else:
        print("class",d,"has no option: X is NOT absorbable"); sys.exit(1)
for d in range(1,H+1): phi[k-d]=(phi[d]-d)%k
bad=0
for a in S:
    for b in S:
        if a==b: continue
        t=(a+phi[(b-a)%k])%k
        assert t==(b+phi[(a-b)%k])%k
        if t not in T: bad+=1
print("k",k,"|T|",len(T),"2|T|>k:",2*len(T)>k,"X",sorted(X),"pairs firing outside T:",bad)
print("T closed:", all((a+phi[(b-a)%k])%k in T for a in T for b in T if a!=b))
print("phi(1..H) =",",".join(str(phi[d]) for d in range(1,H+1)))

# Coloop-free "punctured star" closure system on [k] (points 0..k-1, centre 0):
#   closed sets: empty, all singletons, all S containing 0 with |S| <= k-2, and [k].
# Its lattice of closed sets is atomistic; the maximal join-irreducibles are the atoms {i},
# and |up m_i| = number of closed sets containing i.  Verified by brute force for small k.
from itertools import combinations
from fractions import Fraction as Fr
import math
def family(k):
    F={0,(1<<k)-1}|{1<<i for i in range(k)}
    for r in range(1,k-1):
        for S in combinations(range(1,k),r-1): F.add(1|sum(1<<s for s in S))
    return F
def check(k):
    F=family(k); FULL=(1<<k)-1
    assert all((a&b) in F for a in F for b in F)            # intersection-closed => lattice
    cl=lambda S: min((T for T in F if T&S==S), key=lambda T: bin(T).count('1'))
    assert all((cl(FULL&~(1<<i))>>i)&1 for i in range(k))   # no coloops
    n=len(F); up=[sum(1 for C in F if C>>i&1) for i in range(k)]
    return n,up
for k in range(4,13):
    n,up=check(k) if k<=10 else (None,None)
    nf=2**(k-1)+1; a0=2**(k-1)-(k-1); aj=2**(k-2)-k+3
    if n is not None: assert n==nf and up==[a0]+[aj]*(k-1)
    am=Fr(a0+(k-1)*aj,k); hm=Fr(k)/(Fr(1,a0)+Fr(k-1,aj)); gm=math.exp((math.log(a0)+(k-1)*math.log(aj))/k)
    print(f"k={k:2d} n={nf:5d} n/2={nf/2:8.1f}  up=[{a0}, {aj} x{k-1}]  AM-n/2={float(am)-nf/2:+8.2f}  GM-n/2={gm-nf/2:+8.2f}  HM-n/2={float(hm)-nf/2:+8.2f}")

# Independent re-implementation (exact rationals) of the collapse-charging check for uniform U_{r,k}:
# certifies that every pattern P has value(P) <= 0 (it does not compute the maximum).
# Same mathematics as collapse_charging.cpp, written separately: intersection closure, confinement
# U_P(S) = (meet of C in P containing S) & (meet over C in P of cl(S | C^c)), forced members bounded by
# the larger of an exact point-cover bound and a greedy packing bound (requirements |S| <= 3).
import sys
from fractions import Fraction as Fr
from itertools import combinations
from math import comb
r,k=int(sys.argv[1]),int(sys.argv[2]); FULL=(1<<k)-1
pcnt=lambda x: bin(x).count('1')
closed=lambda S: S if pcnt(S)<=r-1 else FULL
w=lambda S: 2*pcnt(S)-k
POS=[S for S in range(1<<k) if pcnt(S)<=r-1 and w(S)>0]
N={t:sum(comb(k-t,s-t) for s in range(t+1,r) if 2*s>k) for t in range(1,k)}
def value(P):
    K=set(P); fr=list(P)
    while fr:
        nw=[]
        for A in fr:
            for C in P:
                x=A&C
                if x not in K: K.add(x); nw.append(x)
        fr=nw
    def cp(Z):
        if Z==0 or w(Z)>=0: return Fr(0)
        return Fr(sum(1 for C in P if Z&C==Z and Z!=C)*(k-2*pcnt(Z)),N[pcnt(Z)])
    v=Fr(sum(w(C) for C in P)-k)-sum(cp(Z) for Z in K)
    def U(S):
        u=FULL
        for C in P:
            if S&C==S: u&=C
            u&=closed(S|(FULL&~C))
        return u
    def options(S):
        u=U(S); rest=u&~S; out=[]; sub=rest
        while True:
            Z=sub|S
            if closed(Z)==Z: out.append((Z, Fr(0) if Z in K else cp(Z)))
            if sub==0: break
            sub=(sub-1)&rest
        return out
    # requirements
    reqs=[]
    for t in (1,2,3):
        for c in combinations(range(k),t):
            S=sum(1<<i for i in c)
            o=options(S)
            if o and all(c_>0 for _,c_ in o): reqs.append((min(c_ for _,c_ in o), {Z for Z,_ in o}, S))
    # point cover (exact): requirements that are singletons
    pts=[(S,o) for m,o,S in reqs if pcnt(S)==1]
    need=0
    for S,_ in pts: need|=S
    best_cover=Fr(0)
    if need:
        allopt={}
        for S,o in pts:
            for Z in o: allopt[Z]=cp(Z)
        INF=None; dp={0:Fr(0)}
        for m in sorted(range(need+1),key=pcnt):
            if m&need!=m or m not in dp: continue
            for Z,c in allopt.items():
                m2=(m|Z)&need
                if m2!=m and (m2 not in dp or dp[m]+c<dp[m2]): dp[m2]=dp[m]+c
        best_cover=dp[need]
    pack=Fr(0); used=set()
    for m,o,S in sorted(reqs,key=lambda q:-q[0]):
        if not (o&used): pack+=m; used|=o
    return v-max(best_cover,pack)
gain={C:w(C) for C in POS}
nodes=0; worst=None
def rec(P,cand):
    global nodes,worst
    nodes+=1
    v=value(P)
    if worst is None or v>worst: worst=v
    if v>0: print("POSITIVE PATTERN",[bin(C) for C in P],v); sys.exit(1)
    if v+sum(gain[C] for C in cand)<=0: return
    cand=list(cand)
    while cand:
        C=cand.pop(0)
        rec(P+[C],[D for D in cand if (C|D)!=FULL])
sizes=sorted({pcnt(C) for C in POS})
for s0 in sizes:
    C0=(1<<s0)-1
    rec([C0],[C for C in POS if C!=C0 and pcnt(C)<=s0 and (C|C0)!=FULL])
print(f"U_{{{r},{k}}}: all patterns have value <= 0 (max visited {worst} = {float(worst):.4f}), nodes {nodes}")

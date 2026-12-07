# Evaluate collapse-budget candidates on a lattice given as an intersection-closed family F
# (bitmasks over a ground set, containing the full set).  Elements = members of F, order = inclusion.
from fractions import Fraction as Fr
from itertools import combinations
def analyse(F):
    F=sorted(set(F),key=lambda S:(bin(S).count('1'),S)); n=len(F)
    idx={S:i for i,S in enumerate(F)}
    def join(U):
        best=None
        for S in F:
            if S&U==U and (best is None or bin(S).count('1')<bin(best).count('1')): best=S
        return best
    # join-irreducibles: exactly one lower cover
    below=[[T for T in F if T&S==T and T!=S] for S in F]
    J=[]
    for S,b in zip(F,below):
        cov=[T for T in b if not any(T!=U and U&T==T for U in b)]
        if len(cov)==1: J.append(S)
    MJ=[x for x in J if not any(y!=x and y&x==x for y in J)]
    res=[]
    for m in MJ:
        Jout=[x for x in J if x&m!=x]
        up=[S for S in F if S&m==m]
        c=0
        for A in up:
            U=0
            for x in Jout:
                if x&A==x: U|=x
            if join(U)==A: c+=1
        res.append((len(up),c))
    ex=[2*u-n for u,c in res]; cs=[c for u,c in res]
    mc=min(cs)
    R3=any(e<=0 for e,c in zip(ex,cs) if c==mc)
    W=sum(Fr(e,c) for e,c in zip(ex,cs)) if mc>0 else None
    return n,len(J),ex,cs,R3,W
def pstar(k):
    F={0,(1<<k)-1}|{1<<i for i in range(k)}
    for r in range(1,k-1):
        for S in combinations(range(1,k),r-1): F.add(1|sum(1<<s for s in S))
    return F
def star(k):
    return {0}|{1<<i for i in range(1,k)}|{S for S in range(1<<k) if S&1}
def r1fam(k,sizes,G,phi):
    E=k+sum(sizes); FULL=(1<<E)-1; Mm=(1<<k)-1
    closedM={0,Mm}|{1<<i for i in range(k)}|{(1<<a)|(1<<b) for a,b in G}
    blk=[]; c=k
    for l in range(k): blk.append(list(range(c,c+sizes[l]))); c+=sizes[l]
    imps=[(1<<l,x) for l in range(k) for x in blk[l]]
    for (a,b),p in phi.items():
        imps+=[((1<<x)|(1<<y),p) for x in blk[a] for y in blk[b]]
    out=[]
    for S in range(1<<E):
        if (S&Mm) not in closedM and S!=FULL: continue
        if (S&Mm)==Mm and S!=FULL: continue
        if any((P&S)==P and not S>>x&1 for P,x in imps): continue
        out.append(S)
    return out
def show(name,F):
    n,nj,ex,cs,R3,W=analyse(F)
    print(f"{name:28s} n={n:5d} |J|={nj:3d} ex={ex} c={cs} R3={'ok' if R3 else 'FAIL'} W={'c_i=0 somewhere' if W is None else float(W):}",flush=True)
if __name__=="__main__":
    for k in range(4,10): show(f"punctured star k={k}",pstar(k))
    for k in range(4,9): show(f"star k={k}",star(k))
    for t in (1,2,3): show(f"R1-counterexample t={t}",r1fam(4,[0,t,t,0],((0,1),(0,2)),{(1,2):3}))

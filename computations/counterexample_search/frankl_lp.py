# Necessary-condition search: for a closure space on Max J = [k], is
#   max t s.t. 2*sum_{C contains i} f(C) - sum_C f(C) >= t  (all i)
# positive under f(C)>=1, f(full)=1 and the injection inequalities (Lemma 2.13)?
# t <= 0 for every space would prove Frankl for |Max J| = k; t > 0 marks a profile a counterexample would need.
import sys, random, numpy as np
from scipy.optimize import linprog
def closed_family(k, gens):
    FULL=(1<<k)-1; F={0,FULL}|{1<<i for i in range(k)}|set(gens)
    ch=True
    while ch:
        ch=False
        for a in list(F):
            for b in list(F):
                c=a&b
                if c not in F: F.add(c); ch=True
    return sorted(F)
def clos(F,S,FULL):
    c=FULL
    for T in F:
        if T&S==S: c&=T
    return c
def lp(F,k):
    FULL=(1<<k)-1; idx={C:i for i,C in enumerate(F)}; m=len(F); A=[];b=[]
    for i in range(k):
        r=[0.0]*(m+1); r[-1]=1
        for C in F: r[idx[C]] -= (2 if C>>i&1 else 0) - 1
        A.append(r); b.append(0)
    for C in F:
        if C in (0,FULL): continue
        Z=clos(F,FULL&~C,FULL)
        for Y in F:
            if (Y&Z)!=Y or (C&Z)&~Y: continue
            r=[0.0]*(m+1)
            for C1 in F:
                if C1&C==C and (C1&Z)&~Y==0: r[idx[C1]]+=1
            for C2 in F:
                if C2&Y==C2: r[idx[C2]]-=1
            A.append(r); b.append(0)
    bounds=[(1,None)]*m+[(None,1)]; bounds[idx[FULL]]=(1,1)
    res=linprog([0]*m+[-1],A_ub=np.array(A),b_ub=np.array(b),bounds=bounds,method="highs")
    return -res.fun if res.status==0 else None
if __name__=="__main__":
    if __name__=="__main__": k=int(sys.argv[1]); trials=int(sys.argv[2]); random.seed(int(sys.argv[3]))
    best=-1e9
    for t in range(trials):
        ng=random.randint(1,3*k); sz=random.choice([k//2, k//2+1, k-2, k-1, k-1, k-2])
        gens=[sum(1<<x for x in random.sample(range(k),random.randint(2,sz))) for _ in range(ng)]
        F=closed_family(k,gens)
        v=lp(F,k)
        if v is not None and v>best:
            best=v; print(f"trial {t}: closed={len(F)} max_t={v:.4f}",flush=True)
            if v>1e-9: print("POSITIVE", [bin(C) for C in F]); 
    print("best",best)
    
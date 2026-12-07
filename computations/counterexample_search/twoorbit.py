# Two-orbit "size-pattern" closure systems: ground P (p points) + C (q points);
# closed sets = { S : (|S cap P|, |S cap C|) in R }.  Intersection-closed iff for all t,t' in R
# the box [max(0,a+a'-p), min(a,a')] x [max(0,b+b'-q), min(b,b')] lies in R.
# Atomistic (singletons and emptyset closed) => max JIs = atoms.  Exact counts via binomials.
import random, sys
from math import comb
from fractions import Fraction as Fr
def close(R,p,q):
    R=set(R)|{(0,0),(1,0),(0,1),(p,q)}
    ch=True
    while ch:
        ch=False
        L=list(R)
        for (a,b) in L:
            for (c,d) in L:
                for x in range(max(0,a+c-p),min(a,c)+1):
                    for y in range(max(0,b+d-q),min(b,d)+1):
                        if (x,y) not in R: R.add((x,y)); ch=True
    return R
def stats(R,p,q):
    n=sum(comb(p,a)*comb(q,b) for a,b in R)
    dP=sum(comb(p-1,a-1)*comb(q,b) for a,b in R if a>=1)
    dC=sum(comb(p,a)*comb(q-1,b-1) for a,b in R if b>=1)
    cP=sum(comb(p-1,a-1)*comb(q,b) for a,b in R if a>=1 and (a-1,b) not in R)
    cC=sum(comb(p,a)*comb(q-1,b-1) for a,b in R if b>=1 and (a,b-1) not in R)
    gP=sum(comb(p-1,a)*comb(q,b) for a,b in R if a<p and (a+1,b) not in R)
    gC=sum(comb(p,a)*comb(q-1,b) for a,b in R if b<q and (a,b+1) not in R)
    exP,exC=2*dP-n,2*dC-n
    assert exP==cP-gP and exC==cC-gC        # exact budget identity, atomistic case
    W=None if cP==0 or cC==0 else Fr(p*gP,cP)+Fr(q*gC,cC)-(p+q)   # W holds iff W >= 0
    return n,exP,exC,cP,cC,gP,gC,W
if __name__=="__main__":
    random.seed(int(sys.argv[1])); trials=int(sys.argv[2]); pmax=int(sys.argv[3])
    worst=None; ffail=0
    for t in range(trials):
        p=random.randint(1,pmax); q=random.randint(1,pmax)
        gens=[(random.randint(0,p),random.randint(0,q)) for _ in range(random.randint(1,5))]
        R=close(gens,p,q)
        n,exP,exC,cP,cC,gP,gC,W=stats(R,p,q)
        if exP>0 and exC>0: ffail+=1; print("FRANKL FAIL?!",p,q,sorted(R)); 
        if W is not None and (worst is None or W/(p+q)<worst[0]):
            worst=(W/(p+q),p,q,sorted(R),n,exP,exC,cP,cC,gP,gC)
            print(f"W/k={float(W/(p+q)):+.4f} p={p} q={q} n={n} exP={exP} exC={exC} cP={cP} cC={cC} gP={gP} gC={gC}",flush=True)
            if W<0: print("   W FAILS  R=",sorted(R),flush=True)

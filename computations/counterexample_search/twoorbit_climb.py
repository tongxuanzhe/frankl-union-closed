import random, sys
from twoorbit import close, stats
random.seed(int(sys.argv[1])); pmax=int(sys.argv[2]); rest=int(sys.argv[3])
best=None
for r in range(rest):
    p=random.randint(2,pmax); q=random.randint(2,pmax)
    g=[(random.randint(0,p),random.randint(0,q)) for _ in range(random.randint(1,4))]
    def score(g):
        R=close(g,p,q); s=stats(R,p,q)
        return (10**9 if s[7] is None else float(s[7])/(p+q)), R, s
    cur,R,s=score(g)
    for it in range(250):
        h=list(g); m=random.random()
        if m<0.4 and h: i=random.randrange(len(h)); h[i]=(min(p,max(0,h[i][0]+random.choice((-1,1)))),min(q,max(0,h[i][1]+random.choice((-1,0,1)))))
        elif m<0.7: h.append((random.randint(0,p),random.randint(0,q)))
        elif len(h)>1: h.pop(random.randrange(len(h)))
        v,R2,s2=score(h)
        if v<=cur: g,cur,R,s=h,v,R2,s2
    if best is None or cur<best:
        best=cur; n,exP,exC,cP,cC,gP,gC,W=s
        print(f"W/k={cur:+.4f} p={p} q={q} n={n} exP={exP} exC={exC} cP={cP} cC={cC} gP={gP} gC={gC} gens={g}",flush=True)
        if W is not None and W<0: print("  W FAILS R=",sorted(R),flush=True)

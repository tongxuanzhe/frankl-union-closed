import sys, random
from frankl_lp import closed_family, lp
k=int(sys.argv[1]); iters=int(sys.argv[2]); random.seed(int(sys.argv[3]))
FULL=(1<<k)-1
def val(g):
    F=closed_family(k,g); v=lp(F,k); return (v if v is not None else -99), F
# start: random large sets
g=[sum(1<<x for x in random.sample(range(k),random.randint(k//2,k-1))) for _ in range(random.randint(3,2*k))]
cur,F=val(g); best=cur
for it in range(iters):
    h=list(g); r=random.random()
    if r<0.4 and h: i=random.randrange(len(h)); h[i]^=1<<random.randrange(k)
    elif r<0.7: h.append(sum(1<<x for x in random.sample(range(k),random.randint(2,k-1))))
    elif len(h)>1: h.pop(random.randrange(len(h)))
    h=[x for x in h if x not in (0,FULL)]
    v,F2=val(h)
    if v>=cur-1e-9 or random.random()<0.05:
        g,cur,F=h,v,F2
        if cur>best+1e-9:
            best=cur; print(f"it {it} best {best:.4f} closed {len(F)}",flush=True)
            if best>1e-7: print("POSITIVE",[format(C,'0%db'%k) for C in F],flush=True); break
print("final best",best)

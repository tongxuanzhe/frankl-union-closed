# Atomistic lattices = lattices of closed sets of closure systems on [k] with all singletons closed.
# AF-max there <=> average size of closed sets <= k/2.  Search (hill climbing) for closure systems
# WITHOUT coloops (i not in cl([k]-i) for no i) maximizing  avg size - k/2.
import random, sys
def close_family(k, gens):
    FULL=(1<<k)-1; F={0,FULL}|{1<<i for i in range(k)}|set(gens)
    ch=True
    while ch:
        ch=False
        L=list(F)
        for a in L:
            for b in L:
                if a&b not in F: F.add(a&b); ch=True
    return F
def cl(F,S,FULL):
    c=FULL
    for T in F:
        if T&S==S: c&=T
    return c
def val(k,F):
    FULL=(1<<k)-1
    if any((cl(F,FULL&~(1<<i),FULL)>>i)&1==0 for i in range(k)): return None  # has a coloop
    return sum(2*bin(C).count('1')-k for C in F)
k=int(sys.argv[1]); random.seed(int(sys.argv[2])); best=-10**9
for rs in range(int(sys.argv[3])):
    g=[random.getrandbits(k) for _ in range(random.randint(1,6))]
    F=close_family(k,g); v=val(k,F); cur=v if v is not None else -10**9
    for it in range(300):
        h=list(g); r=random.random()
        if r<0.4 and h: h[random.randrange(len(h))]^=1<<random.randrange(k)
        elif r<0.7: h.append(random.getrandbits(k))
        elif len(h)>1: h.pop(random.randrange(len(h)))
        F2=close_family(k,h); v=val(k,F2)
        if v is not None and v>=cur: g,cur,F=h,v,F2
    if cur>best:
        best=cur; print("best 2*sum|C|-k*n =",best,"n=",len(F),"closed sets:",sorted(F,key=lambda c:(bin(c).count('1'),c)) if best>0 else "",flush=True)

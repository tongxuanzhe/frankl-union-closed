# Adversarial search against R1.  Max points 0..k-1 with closure: closed = {}, singletons, edges of G, full.
# Blocks X_l (t points, x <= m_l).  For each NON-edge pair (a,b) a collapse target phi(a,b) (or None):
# (x in X_a, y in X_b) -> phi(a,b).  Any max-set that is not closed -> everything.
# R1 fails iff every closure-minimal max point p has 2|up m_p| > n.
import sys, itertools
def run(k,t,G,phi):
    E=k+k*t; FULL=(1<<E)-1; Mm=(1<<k)-1
    closedM={0,Mm}|{1<<i for i in range(k)}|{(1<<a)|(1<<b) for a,b in G}
    blk=[[k+l*t+j for j in range(t)] for l in range(k)]
    imps=[]
    for l in range(k): imps+=[(1<<l,x) for x in blk[l]]
    for (a,b),p in phi.items():
        if p is None: continue
        for x in blk[a]:
            for y in blk[b]: imps.append(((1<<x)|(1<<y),p))
    n=0; freq=[0]*k
    for S in range(1<<E):
        if (S&Mm) not in closedM and S!=FULL: continue
        if (S&Mm)==Mm and S!=FULL: continue
        if any((P&S)==P and not S>>x&1 for P,x in imps): continue
        n+=1
        for i in range(k): freq[i]+=S>>i&1
    cc=[sum(1 for C in closedM if C>>i&1) for i in range(k)]
    mn=min(cc); mins=[i for i in range(k) if cc[i]==mn]
    return n, min(2*freq[i]-n for i in mins), max(2*freq[i]-n for i in mins)
k=int(sys.argv[1]); t=int(sys.argv[2])
allpairs=[(a,b) for a in range(k) for b in range(a+1,k)]
best=None; tried=0
for r in range(len(allpairs)+1):
    for G in itertools.combinations(allpairs,r):
        nonedges=[pr for pr in allpairs if pr not in G]
        opts=[[None]+[p for p in range(k) if p not in pr] for pr in nonedges]
        for choice in itertools.product(*opts):
            phi=dict(zip(nonedges,choice)); tried+=1
            # validity: collapse target p must not lie in... (a,b) non-edge so cl{a,b} = full: fine
            n,lo,hi=run(k,t,G,phi)
            if best is None or lo>best[0]:
                best=(lo,n,G,phi); print("R1 margin (min over closure-min points of 2|up|-n):",best,flush=True)
print("tried",tried,"best",best)

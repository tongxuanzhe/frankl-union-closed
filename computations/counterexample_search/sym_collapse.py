# Symmetric collapse construction.  Points: max points 0..k-1, blocks X_l (t points each, x <= m_l).
# Implications: l -> X_l ;  (x in X_a, y in X_b), a != b  -> phi(a,b) ;  any 2 max points -> everything (U_{2,k}).
# Report n and min over max points of (2 freq - n)   (Frankl fails iff > 0).
import sys, itertools
def run(k,t,phi):
    E=k+k*t; FULL=(1<<E)-1
    blk=[[k+l*t+j for j in range(t)] for l in range(k)]
    imps=[]
    for l in range(k): imps+=[((1<<l),x) for x in blk[l]]
    for a in range(k):
        for b in range(k):
            if a<b:
                p=phi[(a,b)]
                if p is None: continue
                for x in blk[a]:
                    for y in blk[b]: imps.append(((1<<x)|(1<<y),p))
    Mmask=(1<<k)-1
    n=0; freq=[0]*E
    for S in range(1<<E):
        if bin(S&Mmask).count('1')>=2 and S!=FULL: continue
        if any((P&S)==P and not S>>x&1 for P,x in imps): continue
        n+=1
        for i in range(k):
            if S>>i&1: freq[i]+=1
    return n,[2*f-n for f in freq[:k]]
k=int(sys.argv[1]); t=int(sys.argv[2])
pairs=[(a,b) for a in range(k) for b in range(k) if a<b]
best=None
for choice in itertools.product(*[[None]+[p for p in range(k) if p not in pr] for pr in pairs]):
    phi=dict(zip(pairs,choice))
    n,v=run(k,t,phi)
    if best is None or min(v)>best[0]: best=(min(v),n,v,phi); print(best,flush=True)

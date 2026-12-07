import itertools
def run(k,sizes,G,phi):
    E=k+sum(sizes); FULL=(1<<E)-1; Mm=(1<<k)-1
    closedM={0,Mm}|{1<<i for i in range(k)}|{(1<<a)|(1<<b) for a,b in G}
    blk=[]; c=k
    for l in range(k): blk.append(list(range(c,c+sizes[l]))); c+=sizes[l]
    imps=[]
    for l in range(k): imps+=[(1<<l,x) for x in blk[l]]
    for (a,b),p in phi.items():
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
    return n,[2*f-n for f in freq],cc
for t in range(1,5):
    for G in [((0,1),(0,2)), ()]:
        n,v,cc=run(4,[0,t,t,0],G,{(1,2):3})
        print("G",G,"t",t,"n",n,"2|up m_i|-n:",v,"closed-set counts:",cc, "R1 FAILS" if all(v[i]>0 for i in range(4) if cc[i]==min(cc)) else "")

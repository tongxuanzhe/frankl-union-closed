#!/usr/bin/env python3
# Independent pure-Python checker. Usage: analyze.py k "T-list" [y1 y2]
# Prints freeable points; for the given pair (or all freeable pairs) the classes d in [1,H] with no option c:
#   {x+c : x in S, x+d in S} subset T,  S = T u X.
import sys
k=int(sys.argv[1]); T=set(int(t) for t in sys.argv[2].strip(',').split(',')); H=(k-1)//2
W=[x for x in range(k) if x not in T]
def opts(S,d):
    L=[x for x in S if (x+d)%k in S]
    return [c for c in range(k) if all((x+c)%k in T for x in L)]
def failing(X):
    S=T|set(X); return [d for d in range(1,H+1) if not opts(S,d)]
assert not failing([]), "T not closed?"
fr=[y for y in W if not failing([y])]
print("k",k,"|T|",len(T),"|W|",len(W),"freeable",fr)
pairs=[(int(sys.argv[3]),int(sys.argv[4]))] if len(sys.argv)>4 else [(a,b) for i,a in enumerate(fr) for b in fr[i+1:]]
for (a,b) in pairs:
    f=failing([a,b]); print("pair",a,b,"diff",(b-a)%k,"failing classes",f)
    for d in f:
        print("   class",d,"options for T alone:",opts(T,d)[:40])
# compatibility (jointly free under one phi): for every d, common option for L_d(T u {a}) and L_d(T u {b})
def compat(a,b):
    bad=[]
    for d in range(1,H+1):
        Sa=T|{a}; Sb=T|{b}
        L=[x for x in Sa if (x+d)%k in Sa]+[x for x in Sb if (x+d)%k in Sb]
        if not any(all((x+c)%k in T for x in L) for c in range(k)): bad.append(d)
    return bad
for (a,b) in pairs: print("compat-failing classes for",a,b,":",compat(a,b))

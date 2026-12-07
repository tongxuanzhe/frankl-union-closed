# Enumerate every family P of 4-subsets of [7] with C u C' != [7] for all C, C' in P
# (equivalently: complements form an intersecting family of triples).  For each P compute
#   p  = |P|
#   u_t = #{(S, C) : C in P, S subset C, |S| = t, S in K(P)},  t = 1, 2, 3,
# where K(P) = all intersections of nonempty subfamilies of P.  Output distinct vectors.
from itertools import combinations
quads=[sum(1<<i for i in c) for c in combinations(range(7),4)]
FULL=127
pc=lambda x: bin(x).count('1')
compat=[[ (a|b)!=FULL for b in quads] for a in quads]
vecs=set(); count=0
def closure(P):
    K=set(P); frontier=list(P)
    while frontier:
        new=[]
        for A in frontier:
            for C in P:
                X=A&C
                if X not in K: K.add(X); new.append(X)
        frontier=new
    return K
def rec(start, chosen):
    global count
    if chosen:
        count+=1
        P=[quads[i] for i in chosen]; K=closure(P)
        u=[0,0,0,0]
        for C in P:
            for S in K:
                if S&C==S and S!=C: u[pc(S)]+=1
        vecs.add((len(P),u[1],u[2],u[3],u[0]))
    for j in range(start,35):
        if all(compat[i][j] for i in chosen): rec(j+1, chosen+[j])
rec(0,[])
print("families:",count,"distinct vectors:",len(vecs))
import pickle; pickle.dump(sorted(vecs),open('vecs.pkl','wb'))

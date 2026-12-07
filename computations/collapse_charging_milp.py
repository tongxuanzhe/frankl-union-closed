# Floating-point cross-check (not used in any proof): MILP upper bound for max value(P), uniform U_{r,k}.
# Usage: python3 collapse_charging_milp.py r k [RIGID=1]
# Upper bound for max_P value(P) for uniform U_{r,k} by a MILP using only pairwise intersections:
#   maximize  sum_C w(C) x_C - k - sum_{C, Z subset C} c(Z) u_{Z,C}
#   s.t.      x_C + x_C' <= 1               if C u C' = [k]         (compatibility)
#             u_{Z,C} >= x_C + x_C' - 1     for C' != C with C cap C' = Z, Z nonempty, w(Z) < 0
#             x_{C0} = 1 for a fixed largest C0 (symmetry; one run per size)
# Valid because K(P) contains every pairwise intersection, so the true cost is at least this.
import sys, numpy as np
from itertools import combinations
from math import comb
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix
r,k=int(sys.argv[1]),int(sys.argv[2]); RIGID=int(sys.argv[3]) if len(sys.argv)>3 else 1; FULL=(1<<k)-1
pc=lambda x: bin(x).count('1'); w=lambda S: 2*pc(S)-k
POS=[S for S in range(1<<k) if pc(S)<=r-1 and w(S)>0]
N={t:sum(comb(k-t,s-t) for s in range(t+1,r) if 2*s>k) for t in range(1,k)}
cost=lambda Z: (k-2*pc(Z))/N[pc(Z)] if Z and w(Z)<0 else 0.0
idx={C:i for i,C in enumerate(POS)}; nx=len(POS)
U={}  # (Z,C) -> var index
for C in POS:
    for C2 in POS:
        if C2!=C:
            Z=C&C2
            if cost(Z)>0 and (Z,C) not in U: U[(Z,C)]=nx+len(U)
# rigidity: S subset C in P with |S| + (k-|C|) <= r-1  =>  phi_b(S) = S  (S in G_b)
FORCED={}   # S -> list of C forcing it
for C in POS:
    sub=C
    while sub:
        if sub!=C and cost(sub)>0 and pc(sub)+(k-pc(C))<=r-1: FORCED.setdefault(sub,[]).append(C)
        sub=(sub-1)&C
for S in FORCED:
    for C in POS:
        if S&C==S and S!=C and (S,C) not in U: U[(S,C)]=nx+len(U)
Y={S:nx+len(U)+i for i,S in enumerate(FORCED)}
nv=nx+len(U)+len(Y)
best=-1e9
for s0 in sorted({pc(C) for C in POS}):
    C0=(1<<s0)-1
    c=np.zeros(nv); 
    for C in POS: c[idx[C]]=-w(C)
    for (Z,C),j in U.items(): c[j]=cost(Z)
    rows=[];lo=[];hi=[]
    A=lil_matrix((0,nv))
    cons=[]
    for i,C in enumerate(POS):
        for C2 in POS[i+1:]:
            if (C|C2)==FULL: cons.append(({idx[C]:1,idx[C2]:1},-np.inf,1))
    for C in POS:
        for C2 in POS:
            if C2!=C:
                Z=C&C2
                if (Z,C) in U: cons.append(({idx[C]:1,idx[C2]:1,U[(Z,C)]:-1},-np.inf,1))
    if RIGID:
        for S,Cs in FORCED.items():
            for C in Cs: cons.append(({idx[C]:1,Y[S]:-1},-np.inf,0))        # y_S >= x_C
            for C in POS:
                if S&C==S and S!=C: cons.append(({idx[C]:1,Y[S]:1,U[(S,C)]:-1},-np.inf,1))  # u >= x_C + y_S - 1
    A=lil_matrix((len(cons),nv)); lb=np.empty(len(cons)); ub=np.empty(len(cons))
    for t,(d,l,h) in enumerate(cons):
        for j,v in d.items(): A[t,j]=v
        lb[t]=l; ub[t]=h
    lbv=np.zeros(nv); ubv=np.ones(nv); lbv[idx[C0]]=1
    for C in POS:
        if pc(C)>s0: ubv[idx[C]]=0
    integ=np.zeros(nv); integ[:nx]=1
    res=milp(c,constraints=LinearConstraint(A.tocsr(),lb,ub),bounds=Bounds(lbv,ubv),integrality=integ,options={"time_limit":3000,"mip_rel_gap":0})
    val=-res.fun-k if res.x is not None else None
    bnd=-res.mip_dual_bound-k if hasattr(res,'mip_dual_bound') and res.mip_dual_bound is not None else None
    P=[C for C in POS if res.x is not None and res.x[idx[C]]>0.5]
    print(f"U_{{{r},{k}}} largest size {s0}: status {res.status} ({res.message}); best value {val}, proven upper bound {bnd}; |P|={len(P)} sizes {sorted(pc(C) for C in P)}",flush=True)

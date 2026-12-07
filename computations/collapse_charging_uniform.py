# Theorem 10.6 check: collapse charging for every uniform Max-J closure U_{r,k} (closed sets: all
# sets of size <= r-1, and [k]), 2 <= r <= k-1, k <= K.  Exact rational arithmetic throughout.
# For a residual b serving the family P of positive closed sets (|C| = s > k/2), each C in P is charged
#   rigid(s) = sum_{t=1}^{min(r-1-(k-s), s-1), 2t<k} C(s,t) (k-2t)/N_t     (rigidity lemma 10.5)
# plus, for pairwise intersections Z = C cap C' that are neither rigid nor of weight >= 0,
#   c_min(s) * ceil(max(0, p-1-F(s)) / M(s))                              (distinct costly Z's)
# where p = |P| <= sum_s C(k-1, k-s-1) (complements form an intersecting family: EKR).
# Bounds tried in order: (A) per-set net <= 0; (B) EKR-weighted net; (C) rigidity + pairwise.
# value(P) <= bound < 0 for every P  =>  sum_i (2|up m_i| - n) <= W0 < 0  =>  Frankl.
from fractions import Fraction as Fr
from math import comb, ceil
import sys
K=int(sys.argv[1]) if len(sys.argv)>1 else 10
allok=True
for k in range(3,K+1):
    for r in range(2,k):
        pos=[s for s in range(1,r) if 2*s>k]
        W0=-sum(comb(k,s)*(2*s-k) for s in range(r,k))
        assert W0<0
        if not pos: print(f"U_{r},{k}: W0 = {W0}; no positive closed set: sum <= W0"); continue
        N={t:sum(comb(k-t,s-t) for s in pos if s>t) for t in range(1,k)}
        c=lambda t: Fr(k-2*t,N[t]) if 0<t and 2*t<k else Fr(0)
        R={s:r-1-(k-s) for s in pos}
        rigid={s:sum(comb(s,t)*c(t) for t in range(1,min(R[s],s-1)+1)) for s in pos}
        net={s:(2*s-k)-rigid[s] for s in pos}
        ekr={s:comb(k-1,k-s-1) for s in pos}
        if max(net.values())<=0:
            print(f"U_{r},{k}: W0 = {W0}; (A) max per-set net {max(net.values())} <= 0: value <= -{k}"); continue
        B=sum(max(v,0)*ekr[s] for s,v in net.items())-k
        if B<0: print(f"U_{r},{k}: W0 = {W0}; (B) EKR-weighted bound value <= {B}"); continue
        par={}
        for s in pos:
            F=0; M=0; cm=None
            for t in range(0,s+1):
                mult=sum(comb(k-s,s2-t) for s2 in pos if s2>=t and s2-t<=k-s and s+s2-t<=k-1 and not (s2==s and t==s))
                if mult==0: continue
                if t==s or 2*t>=k or t<=R[s]: F+=comb(s,t)*mult
                else: M=max(M,mult); cm=c(t) if cm is None else min(cm,c(t))
            par[s]=(F,M,cm)
        pmax=sum(ekr.values()); worst=None
        for p in range(1,pmax+1):
            b=max(net[s]-(par[s][2]*ceil(max(0,p-1-par[s][0])/par[s][1]) if par[s][1] else 0) for s in pos)
            v=p*b-k; worst=v if worst is None else max(worst,v)
        ok=worst<0; allok&=ok
        print(f"U_{r},{k}: W0 = {W0}; (C) rigidity + pairwise bound value <= {worst}" + ("" if ok else "   NOT SETTLED"))
print("ALL SETTLED" if allok else "some closures not settled")

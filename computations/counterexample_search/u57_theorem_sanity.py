# Random closure systems on M u X (|M| = 7) with the U_{5,7} skeleton; keep those whose lattice has
# Max-J closure exactly U_{5,7}; check the theorem  sum_i (2|up m_i| - n) <= -98.
import random, sys
from itertools import combinations
sys.path.insert(0,'/home/user/frankl-union-closed/computations/counterexample_search')
random.seed(int(sys.argv[1])); X=int(sys.argv[2]); E=7+X; FULL=(1<<E)-1; MM=127
U57={sum(1<<i for i in c) for r in range(5) for c in combinations(range(7),r)}|{MM}
hits=0; worst=-10**9
for trial in range(int(sys.argv[3])):
    imps=[]
    for _ in range(random.randint(2,14)):
        x=random.randrange(7,E); P=0
        while bin(P).count('1')<random.randint(1,4):
            y=random.randrange(E)
            if y!=x: P|=1<<y
        if bin(P&MM).count('1')>4: continue
        imps.append((P,x))
    F=[]
    for S in range(FULL+1):
        if bin(S&MM).count('1')>=5 and S!=FULL: continue
        if any(P&S==P and not S>>x&1 for P,x in imps): continue
        F.append(S)
    # lattice = F under inclusion; JIs, Max J
    Fs=set(F)
    J=[]
    for S in F:
        if S==0: continue
        b=[T for T in F if T&S==T and T!=S]
        if sum(1 for T in b if not any(U!=T and U&T==T for U in b))==1: J.append(S)
    MJ=[x for x in J if not any(y!=x and y&x==x for y in J)]
    if len(MJ)!=7: continue
    Bs={frozenset(i for i,m in enumerate(MJ) if A&m==m) for A in F}
    if {sum(1<<i for i in B) for B in Bs}!=U57: continue
    n=len(F); s=sum(2*sum(1 for A in F if A&m==m)-n for m in MJ)
    hits+=1; worst=max(worst,s)
    if s>-98: print("THEOREM VIOLATED", imps, n, s); break
print(f"seed {sys.argv[1]} X={X}: lattices with Max-J closure U_5,7: {hits}, max sum_i(2|up m_i|-n) = {worst}  (theorem: <= -98)")

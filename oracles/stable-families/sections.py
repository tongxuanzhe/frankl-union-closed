"""Small integer checks for the additional examples in Sections 4, 7 and 8."""
from fractions import Fraction as F
from itertools import product, combinations

def price():
    # Exact value of 2**(8 D_0) in the four-entry example.
    vals=(3,2,3)
    numer=1
    for mass,val in zip((1,1,2),vals):
        numer *= (val*(3+val))**mass
    power = F(11**8,numer)
    assert power==F(214358881,58320) < 4096
    print("local price check",power)

def sections():
    # First three low bits form D. Bits 3, 4 and 5 denote a,b,c.
    sec=[set(range(16)),set(range(8)),set(range(8)),
         {v|(b<<4) for v,b in product(range(8),range(2))}|{32}]
    counts = [len(s) for s in sec]
    assert counts == [16,8,8,17]
    change=[-sum(counts)*v for v in counts]
    for i,j in product(range(4),repeat=2):
        assert all(x&y in sec[i&j] for x in sec[i] for y in sec[j])
        change[i&j]+=counts[i]*counts[j]
    assert change==[656,-56,-56,-544]
    assert F(17,16)**5<2 and 112*5>544
    print("section mass changes", change)

def powerset_block(n,offset):
    return {v<<offset for v in range(1<<n)}

def weighted():
    # Only the lower family has to be enumerated. The large cube is counted symbolically.
    for t,k,l in [(3,7,5),(5,10,3)]:
        a=[powerset_block(k,k*j) for j in range(t)]
        b=[powerset_block(l,t*k+l*j) for j in range(t)]
        pure=set.union(*a)
        aux={0}
        for idx in combinations(range(t),t-2):
            aux.update(sum(y) for y in product(*(b[j] for j in idx)))
        mixed=set()
        for i in range(t):
            mixed.update(max(a[i])|sum(y) for y in product(*(b[j] for j in range(t) if i!=j)))
        sub=pure|aux|mixed
        columns=[sum((x>>i)&1 for x in sub) for i in range(t*(k+l))]
        M=(1<<(t*k))+len(sub)-len(pure)+1
        if t==3:
            assert (len(sub),M)==(3544,2100315)
            assert columns==[1087]*21+[1040]*15
            assert M**(2*1040)>len(sub)**len(sub)
        else:
            assert (len(pure),len(aux),len(sub))==(5116,3956,29546)
            assert (1<<50)<M<(1<<51)
            assert columns==[4607]*50+[9484]*15
            assert len(sub)<1<<15 and F(15,50)<F(min(2*4607,9484),len(sub))
            assert 2+F(6,1024)<F(80*4,3*51)
            assert 25+F(15+5*12+80,1024)<F(80,3)
        print("weighted example",len(columns),M,len(sub),sorted(set(columns)))

if __name__=="__main__":
    price()
    sections()
    weighted()

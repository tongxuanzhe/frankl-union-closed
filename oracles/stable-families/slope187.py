# Exact certificate for the entropy comparison in manuscript 187.
# Core arithmetic uses the Python standard library only.
from fractions import Fraction as F
from functools import lru_cache

def series(y):
    # log((1+y)/(1-y)), 0 <= y <= 1/3
    assert 0<=y<=F(1,3)
    a=y; step=y*y; total=F(0)
    for j in range(32):
        total+=2*a/(2*j+1); a*=step
    return total,total+2*a/(65*(1-step))

ln2l,ln2h=series(F(1,3))
assert F(2,3)<ln2l<ln2h<1

@lru_cache(None)
def log2(n):
    assert n>0
    k=n.bit_length()-1; p=1<<k
    lo,hi=series(F(n-p,n+p))
    return k+lo/ln2h,k+hi/ln2l

@lru_cache(None)
def h(t):
    assert 0<=t<=1
    if not t or t==1:return F(0)
    l,k=t.numerator,t.denominator
    a,A=log2(k); b,B=log2(l); c,C=log2(k-l)
    lo=a-t*B-(1-t)*C; hi=A-t*b-(1-t)*c
    assert hi-lo<F(1,10**29)
    return (hi+lo)/2

M,N,Q=200,50,10**10
WINDOWS=[(200,300,900,25),(300,365,1450,35),(365,410,1950,48),
         (410,440,2400,62),(440,455,2600,70),(455,470,2765,77),
         (470,485,2940,84),(485,500,3120,92)]

def grid():
    xs=sorted({1-F(j*j,M*M) for j in range(M+1)} | {F(3,5)})
    assert xs[0]==0 and xs[-1]==1
    for x in xs:
        p=(1-x)/2
        d=1-h(p)
        r=0 if x<F(3,5) else d-x+h(F(1,5))-F(2,5)
        if p:
            assert p>=F(1,2*M*M)
            g=h(2*p*p)/(2*p)+p-(1-p)*h(p/(2*(1-p)))-h(p)
        else:g=F(0)
        assert (x*Q).denominator==1
        yield tuple(round(Q*y) for y in [x,d,g,r])

def verify():
    rows=list(grid())
    scale=2000*N*Q
    # Input a = 1000 t. T = 2000 tau. L = 1000 lambda.
    # (A,B)=(5,2). K=(5t-1)/2. One unit below is 1/scale.
    allchecks=[]; cursor=200
    for b0,b1,T,L in WINDOWS:
        assert cursor==b0<b1 and 0<=L<=1000 and T>0
        cursor=b1
        for a in (b0,b1):
            out=[]
            target=F(a,1000)*F(T+2*L-(5*a-1000),2000)
            table=[(N*(T*x-(5*a-1000)*d-5*(1000-a)*g),
                    2*N*L*(Q-x),d,r) for x,d,g,r in rows]
            lower=[max(base-4000*j*d for base,_,d,r in table)
                   for j in range(N+1)]
            for j in range(N+1):
                z=F(j,N)
                # dy=2,1,0,-1,-2 corresponds to u=0,1/4,1/2,3/4,1.
                top=[max(base+add-2000*j*d+1000*j*dy*r
                         for base,add,d,r in table)
                     for dy in (2,1,0,-1,-2)]
                a1=F(2*sum(top)-top[0]-top[-1],8*scale)
                a2=F(2*sum(lower[j:])-lower[j]-lower[-1],2*N*scale)
                err=F(12,M*M)+F(1,4*N*N)+F(6,Q)
                gap=target-z*a1-a2-err
                assert gap>0,(b0,b1,a,j,gap)
                out.append((gap,a,j,T,L))
            allchecks.extend(out)
    assert cursor==500 and T>=2000
    print('rational grid',M,N,Q,'nodes',len(rows),'checks',len(allchecks))
    print('minimum certified slack and (1000t, 50z, 2000tau, 1000lambda)',min(allchecks))
    return min(allchecks)[0]

if __name__=='__main__':verify()

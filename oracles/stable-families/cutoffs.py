"""Reproduce the entropy cutoffs with rational upper and lower bounds."""
from fractions import Fraction as F
from slope187 import log2, verify as check_grid

def interval(p):
    assert 0 < p < 1
    a,b = p.numerator, p.denominator
    l,h = log2(b)
    x,X = log2(a)
    y,Y = log2(b-a)
    return l-p*X-(1-p)*Y, h-p*x-(1-p)*y

def test(k, p, sign):
    a,A = interval(p)
    b,B = interval(p*(2-p))
    lo,hi = k*b-(k+1)*A, k*B-(k+1)*a
    assert lo > 0 if sign > 0 else hi < 0
    print('ratio test', k, p, 'sign', sign)

def main():
    for k,root in [(2,9793362037),(7,29490990875)]:
        test(k,F(root,10**11),1)
        test(k,F(root+1,10**11),-1)
    a,A=interval(F(1,4))
    b,B=interval(F(7,16))
    c,C=interval(F(3,8))
    assert 7*b>F(853,100)*A
    assert c-A/2>F(54,100)
    assert F(3,4)**2>=F(1,4)
    print('quarter estimates and mask information passed')
    gap=check_grid()
    assert gap>F(1,1200)
    print('all scalar certificates passed')
if __name__=='__main__':
    main()

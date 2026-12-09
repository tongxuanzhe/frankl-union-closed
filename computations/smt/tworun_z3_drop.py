# Two-run lemma for all odd k, by Presburger (z3). W = [0,a) u [a+p, a+p+b), T = complement, k = 2h+1, n = a+b <= h.
# Claim: every y in W has some d in {n, i+1, l-i, h} (i = offset of y in its run, l = run length) that is hard for y
# (y +- d in T) and admits no c with L_d(T u {y}) + c subset T.  Counterexample search (expect unsat):
#   exists params, y, c_1..c_4  forall x:  AND_j [ not hard(d_j)  or  (x in S and x+d_j in S -> x + c_j in T) ].
import sys
from z3 import *
h,a,b,p,q,y = Ints('h a b p q y'); k = 2*h+1; n = a+b
cs = Ints('c1 c2 c3 c4')
def inWr(r): return Or(r < a, And(r >= a+p, r < a+p+b))
def red(z, pred): return Or([And(z - j*k >= 0, z - j*k < k, pred(z - j*k)) for j in range(4)])
def inW(z): return red(z, inWr)
def inT(z): return red(z, lambda r: Not(inWr(r)))
def eqmod(u, v): return Or([u - v == j*k for j in range(-3,4)])
def inS(z): return Or(inT(z), eqmod(z, y))
in1 = And(y >= 0, y < a); in2 = And(y >= a+p, y < a+p+b)
i = If(in1, y, y - a - p); l = If(in1, a, b)
import os; ds = [n, i+1, l-i, h]; drop = int(os.environ.get("DROP","-1")); ds = [d for j,d in enumerate(ds) if j != drop]; cs = cs[:len(ds)]
x = Int('x'); s = Solver()
s.add(h >= 2, a >= 1, b >= 1, p >= 1, q >= 1, a+b+p+q == k, a+b <= h, Or(in1, in2))
for c in cs: s.add(c >= 0, c < k)
if len(sys.argv) > 1: s.add(k == int(sys.argv[1]))
hard = [And(inT(y + d), inT(y + k - d)) for d in ds]
s.add(ForAll([x], And([Or(Not(hard[j]), Implies(And(x >= 0, x < k, inS(x), inS(x + ds[j])), inT(x + cs[j]))) for j in range(len(ds))])))
s.set('timeout', 1800000)
r = s.check(); print('k =', sys.argv[1] if len(sys.argv) > 1 else 'all', ':', r)
if r == sat: print(s.model())

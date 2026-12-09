# Presburger encoding of the half-step lemma for two-run W:
#   W = [0,a) u [a+p, a+p+b) on Z_k, k = 2h+1, T = complement, n = a+b <= h, y in W, delta = h+1 (2*delta = 1 mod k).
#   Claim: if y +- delta in T (class H hard for y), then no c with L_delta(T u {y}) + c subset T.
# We ask z3 for a counterexample: exists params, y, c with  forall x in [0,k): x in S and x+delta in S  ->  x+c in T.
import sys
from z3 import *
def build(fixk=None, drop_hard=False):
    h,a,b,p,q,y,c = Ints('h a b p q y c'); k = 2*h+1; delta = h+1
    def inW(z):   # z in [0, 3k): reduce by 0,1,2 multiples of k
        return Or([And(z - j*k >= 0, z - j*k < k, Or(z - j*k < a, And(z - j*k >= a+p, z - j*k < a+p+b))) for j in range(3)])
    def inT(z):
        return Or([And(z - j*k >= 0, z - j*k < k, Not(Or(z - j*k < a, And(z - j*k >= a+p, z - j*k < a+p+b)))) for j in range(3)])
    def eqmod(u, v):  # u, v in [0,3k)
        return Or([u - v == j*k for j in range(-2,3)])
    def inS(z): return Or(inT(z), eqmod(z, y))
    x = Int('x')
    s = Solver()
    s.add(h >= 2, a >= 1, b >= 1, p >= 1, q >= 1, a+b+p+q == k, a+b <= h)
    s.add(Or(And(y >= 0, y < a), And(y >= a+p, y < a+p+b)))
    s.add(c >= 0, c < k)
    if fixk is not None: s.add(k == fixk)
    if not drop_hard: s.add(inT(y + delta), inT(y + k - delta))
    s.add(ForAll([x], Implies(And(x >= 0, x < k, inS(x), inS(x + delta)), inT(x + c))))
    return s, (h,a,b,p,q,y,c)
mode = sys.argv[1] if len(sys.argv) > 1 else 'all'
if mode == 'test':   # sanity: without hardness a model must exist (c = 0 or delta)
    s, v = build(fixk=17, drop_hard=True); print('no-hard k=17:', s.check()); print(s.model())
    s, v = build(fixk=17); print('hard k=17:', s.check())
else:
    s, v = build(); s.set('timeout', int(sys.argv[2]) if len(sys.argv) > 2 else 600000)
    r = s.check(); print('all k:', r)
    if r == sat: print(s.model())

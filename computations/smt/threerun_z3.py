# 3-run pair lemma, all odd k (Presburger, z3). W = runs [E0,E1) u [E2,E3) u [E4,E5) (step 1), T = complement,
# y = i, y' = i+1 both in the first run. Claim: some candidate class d has no common option for y and y'
# (no c with L_d(T u {y}) + c and L_d(T u {y'}) + c both inside T).  Counterexample search (expect unsat).
import sys, os
from z3 import *
h,l1,l2,l3,g1,g2,g3,i = Ints('h l1 l2 l3 g1 g2 g3 i'); k = 2*h+1; n = l1+l2+l3
E = [0, l1, l1+g1, l1+g1+l2, l1+g1+l2+g2, l1+g1+l2+g2+l3, k]
def inWr(r): return Or(And(r >= E[0], r < E[1]), And(r >= E[2], r < E[3]), And(r >= E[4], r < E[5]))
def red(z, pred): return Or([And(z - j*k >= 0, z - j*k < k, pred(z - j*k)) for j in range(3)])
def inT(z): return red(z, lambda r: Not(inWr(r)))
def eqmod(u, v): return Or([u - v == j*k for j in range(-2,3)])
y1, y2 = i, i+1
def inS(z, y): return Or(inT(z), eqmod(z, y))
t3a, t3b = Ints('t3a t3b')
raw = {}
spec = os.environ.get('CANDS', 'E3-0,E5-1,E2-1,E2-2,E4-1,E4-2,E5--1,E1--1,E0-1,E0-2,H-1,t3a,t3b')
for nm in spec.split(','):
    if nm.startswith('E'):
        j, s_ = nm[1:].split('-', 1); s_ = -int(s_[1:]) if s_.startswith('-') else int(s_)
        raw[nm] = E[int(j)] - i - s_
    elif nm == 'H': raw[nm] = h
    elif nm == 'H-1': raw[nm] = h - 1
    elif nm == 't3a': raw[nm] = t3a
    elif nm == 't3b': raw[nm] = t3b
s = Solver()
s.add(h >= 2, l1 >= 2, l2 >= 1, l3 >= 1, g1 >= 1, g2 >= 1, g3 >= 1, n + g1 + g2 + g3 == k, n <= h, i >= 0, i <= l1 - 2)
s.add(k - 3*t3a >= 0, k - 3*t3a <= 2, 3*t3b - k >= 0, 3*t3b - k <= 2)
if len(sys.argv) > 1: s.add(k == int(sys.argv[1]))
x = Int('x'); body = []
for nm, r in raw.items():
    D = Int('D_' + nm); c = Int('c_' + nm)
    s.add(Or([D == r + t*k for t in range(-2, 3)]), D >= 0, D < k, c >= 0, c < k)
    ok = Or(D == 0, And(Implies(And(inS(x, y1), inS(x + D, y1)), inT(x + c)), Implies(And(inS(x, y2), inS(x + D, y2)), inT(x + c))))
    body.append(ok)
s.add(ForAll([x], Implies(And(x >= 0, x < k), And(body))))
s.set('timeout', int(os.environ.get('TO', '3600000')))
r = s.check(); print('k =', sys.argv[1] if len(sys.argv) > 1 else 'all', ':', r)
if r == sat:
    mdl = s.model(); print({str(v): mdl[v] for v in [h,l1,l2,l3,g1,g2,g3,i]})
if os.environ.get('OUT'): open(os.environ['OUT'], 'w').write(s.to_smt2())

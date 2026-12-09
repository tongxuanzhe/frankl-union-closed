# CEGAR for the 3-run pair lemma (all odd k). Candidates are linear expressions in E0..E6, i, h, l1..l3, g1..g3, t3a, t3b.
import sys, os, time
from z3 import *
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from ivcheck import norm, separating
h,l1,l2,l3,g1,g2,g3,i,t3a,t3b = Ints('h l1 l2 l3 g1 g2 g3 i t3a t3b'); k = 2*h+1; n = l1+l2+l3
E = [0, l1, l1+g1, l1+g1+l2, l1+g1+l2+g2, l1+g1+l2+g2+l3, k]
env = {'E%d'%j: E[j] for j in range(7)}; env.update(dict(i=i, h=h, l1=l1, l2=l2, l3=l3, g1=g1, g2=g2, g3=g3, t3a=t3a, t3b=t3b))
def inWr(r): return Or(And(r >= E[0], r < E[1]), And(r >= E[2], r < E[3]), And(r >= E[4], r < E[5]))
def red(z, pred): return Or([And(z - j*k >= 0, z - j*k < k, pred(z - j*k)) for j in range(3)])
def inT(z): return red(z, lambda r: Not(inWr(r)))
def eqmod(u, v): return Or([u - v == j*k for j in range(-2,3)])
def inS(z, y): return Or(inT(z), eqmod(z, y))
def solve(cands, fixk=None):
    s = Solver()
    s.add(h >= 2, l1 >= 2, l2 >= 1, l3 >= 1, g1 >= 1, g2 >= 1, g3 >= 1, n + g1 + g2 + g3 == k, n <= h, i >= 0, i <= l1 - 2)
    s.add(k - 3*t3a >= 0, k - 3*t3a <= 2, 3*t3b - k >= 0, 3*t3b - k <= 2)
    if fixk: s.add(k == fixk)
    x = Int('x'); body = []
    for idx, ex in enumerate(cands):
        r = eval(ex, {}, env); D = Int('D%d'%idx); c = Int('c%d'%idx)
        s.add(Or([D == r + t*k for t in range(-3, 4)]), D >= 0, D < k, c >= 0, c < k)
        body.append(Or(D == 0, And(Implies(And(inS(x, i), inS(x + D, i)), inT(x + c)), Implies(And(inS(x, i+1), inS(x + D, i+1)), inT(x + c)))))
    s.add(ForAll([x], Implies(And(x >= 0, x < k), And(body))))
    s.set('timeout', 3600000)
    return s, s.check()
pool = []
for j in range(1, 6):
    for sh in range(-3, 4): pool.append('E%d-i-(%d)' % (j, sh))
for sh in range(0, 4): pool.append('h-(%d)' % sh)
pool += ['t3a', 't3b', 't3a-1', 't3b+1']
for nm in ['l1','l2','l3','g1','g2','g3']:
    for sh in (-1, 0, 1): pool.append('%s+(%d)' % (nm, sh))
cands = os.environ.get('CANDS', 'E3-i-(0),E5-i-(1),E2-i-(1),E2-i-(2),E4-i-(1),E4-i-(2),E5-i-(-1),E1-i-(-1),E0-i-(1),E0-i-(2),h-(1),t3a,t3b').split(',')
cands = [c.replace('E0-i', '-i') for c in cands]
it = 0
while True:
    it += 1; t0 = time.time(); s, r = solve(cands); print('iter', it, 'cands', len(cands), '->', r, '%.0fs' % (time.time()-t0), flush=True)
    if r != sat: break
    M = s.model(); val = {str(v): M.eval(v, model_completion=True).as_long() for v in [h,l1,l2,l3,g1,g2,g3,i,t3a,t3b]}
    K = 2*val['h']+1; Ev = [0, val['l1'], val['l1']+val['g1'], val['l1']+val['g1']+val['l2'], val['l1']+val['g1']+val['l2']+val['g2'], val['l1']+val['g1']+val['l2']+val['g2']+val['l3'], K]
    T = norm([(Ev[1], Ev[2]), (Ev[3], Ev[4]), (Ev[5], Ev[6])], K)
    sep = separating(T, val['i'], val['i']+1, K, range(1, val['h']+1))
    print('  model', val, 'k', K, 'separating', sep[:12], flush=True)
    if not sep: print('  *** GENUINE COMPATIBLE PAIR ***'); break
    vals = {'E%d'%j: Ev[j] for j in range(7)}; vals.update({kk: val[kk] for kk in val})
    hits = []
    for ex in pool:
        if ex in cands: continue
        v = eval(ex, {}, vals) % K; v = min(v, K - v)
        if v in sep: hits.append(ex)
    if not hits: print('  no pool expression matches; stop'); break
    print('  adding', hits[0], '(matches:', hits[:6], ')', flush=True); cands.append(hits[0])
print('final candidates:', ','.join(cands))

# Hill-climb over closure spaces on k points maximising the residual-LP margin t (t > 0: the residual
# LP does NOT exclude a Frankl counterexample with this Max-J closure).  Saves every closure with t > 0.
import sys, random, pickle
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)) + '/..')
from residual_lp import residual_lp, closed_family
k = int(sys.argv[1]); iters = int(sys.argv[2]); random.seed(int(sys.argv[3])); out = sys.argv[4]
FULL = (1 << k) - 1
def val(g):
    F = closed_family(k, g); v = residual_lp(F, k, maxt=True); return (v if v is not None else -99), F
found = {}
for restart in range(1000):
    g = [sum(1 << x for x in random.sample(range(k), random.randint(k // 2, k - 1))) for _ in range(random.randint(3, 2 * k))]
    cur, F = val(g)
    for it in range(iters):
        h = list(g); r = random.random()
        if r < 0.4 and h: i = random.randrange(len(h)); h[i] ^= 1 << random.randrange(k)
        elif r < 0.7: h.append(sum(1 << x for x in random.sample(range(k), random.randint(2, k - 1))))
        elif len(h) > 1: h.pop(random.randrange(len(h)))
        h = [x for x in h if x not in (0, FULL)]
        v, F2 = val(h)
        if v >= cur - 1e-9 or random.random() < 0.05:
            g, cur, F = h, v, F2
            if cur > 1e-7 and tuple(F) not in found:
                found[tuple(F)] = cur
                print(f"restart {restart} it {it}: residual LP margin {cur:.4f}, closed sets {len(F)}", flush=True)
                pickle.dump(found, open(out, 'wb'))

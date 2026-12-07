# Dense near-uniform random closures on k points (no coloop): count those proved by the fibre LP
# (Lemma 2.13 only), those needing the residual LP, and those proved by neither.
# Usage: python3 residual_lp_dense_sample.py k seed seconds out.pkl   (pickle: (neither, residual_only))
import sys, random, pickle, time
sys.path.insert(0, '/home/user/frankl-union-closed/computations')
from residual_lp import residual_lp, closed_family, closure_fn
from itertools import combinations
k = int(sys.argv[1]); random.seed(int(sys.argv[2])); T = float(sys.argv[3])
FULL = (1 << k) - 1
sets = {s: [sum(1 << x for x in c) for c in combinations(range(k), s)] for s in range(2, k)}
st = {"coloop": 0, "old": 0, "new_only": 0, "neither": 0}; hard = []; newonly = []; t0 = time.time()
while time.time() - t0 < T:
    gens = []
    for s in range(2, k):
        p = random.choice([0, 0, 0.3, 0.6, 0.9, 1.0]) if s >= k // 2 else random.choice([0, 0.1, 1.0])
        gens += [S for S in sets[s] if random.random() < p]
    F = closed_family(k, gens); cl = closure_fn(F, FULL)
    if any(not (cl(FULL & ~(1 << i)) >> i & 1) for i in range(k)): st["coloop"] += 1; continue
    if residual_lp(F, k, use_resid=False): st["old"] += 1; continue
    if residual_lp(F, k): st["new_only"] += 1; newonly.append(F)
    else: st["neither"] += 1; hard.append(F)
print(k, st, flush=True)
pickle.dump((hard, newonly), open(f'{sys.argv[4]}', 'wb'))

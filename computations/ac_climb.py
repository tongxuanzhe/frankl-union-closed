import sys, random, itertools
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from adaptive_coupling import value, maxfreq
n = int(sys.argv[1]); seed = int(sys.argv[2]); iters = int(sys.argv[3])
random.seed(seed)
U = 1 << n
def gain(F): 
    V, l = value(F, n); return V - l
best_overall = (9, None)
for restart in range(10**9):
    F = set(random.sample(range(U), random.randint(3, U // 2)))
    while len(F) >= 2 and maxfreq(sorted(F), n) >= 0.5:
        F.discard(max(F, key=lambda s: bin(s).count('1')))
    if len(F) < 2: continue
    g = gain(sorted(F)); T = 0.02
    for it in range(iters):
        G = set(F); s = random.randrange(U)
        G.symmetric_difference_update({s})
        if len(G) < 2 or maxfreq(sorted(G), n) >= 0.5: continue
        g2 = gain(sorted(G))
        if g2 < g or random.random() < 2.718 ** ((g - g2) / T):
            F, g = G, g2
        T *= 0.995
        if g < best_overall[0]:
            best_overall = (g, sorted(F)); print(f"restart {restart} it {it} gain {g:.3e} N={len(F)} mf={maxfreq(sorted(F),n):.4f} F={sorted(F)}", flush=True)
        if g <= 1e-9:
            print("IDENTITY-ORDER FAILURE", sorted(F), flush=True)
            sys.exit()
    if restart > 400: break

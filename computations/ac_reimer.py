# Does the adaptive coupling method imply Reimer's average-size theorem?
# Reimer: union-closed F has sum_A |A| >= (|F|/2) log2|F|. The method implies it iff every
# family with sum_A |A| < (|F|/2) log2|F| has V(F) > ln|F| (some order). Exhaustive, small n.
import sys, os, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from adaptive_coupling import value
from math import log2
n = int(sys.argv[1]); TOL = 1e-9
orders = list(itertools.permutations(range(n)))
tot = fail = 0; ex = []
for mask in range(1, 1 << (1 << n)):
    F = [s for s in range(1 << n) if mask >> s & 1]
    N = len(F)
    if N < 2: continue
    tot_size = sum(bin(s).count('1') for s in F)
    if 2 * tot_size >= N * log2(N) - 1e-12: continue
    tot += 1
    g = max(value(F, n, o)[0] - value(F, n, o)[1] for o in orders)
    if g <= TOL:
        fail += 1
        if len(ex) < 8: ex.append((F, round(tot_size / N, 3), round(log2(N) / 2, 3)))
print(f"n={n}: {tot} families below Reimer's bound; adaptive method gives no gain on {fail}; examples {ex}")

# Independent check: replace the closed-form one-step optimum by a fine grid search,
# and compare symmetric vs general DP properly.
import sys, random
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from adaptive_coupling import value, h
from adaptive_coupling_sym import sym_value
from functools import lru_cache
def value_grid(F, n, G=2000):
    @lru_cache(maxsize=None)
    def mem(i, pre):
        m = (1 << i) - 1; return tuple(s for s in F if s & m == pre)
    @lru_cache(maxsize=None)
    def W(i, a, b):
        if i == n: return 0.0
        Ma, Mb = mem(i, a), mem(i, b)
        x = sum(s >> i & 1 for s in Ma) / len(Ma); y = sum(s >> i & 1 for s in Mb) / len(Mb)
        a1, b1 = a | 1 << i, b | 1 << i
        W11 = W(i+1, a1, b1) if x > 0 and y > 0 else 0
        W10 = W(i+1, a1, b) if x > 0 and y < 1 else 0
        W01 = W(i+1, a, b1) if x < 1 and y > 0 else 0
        W00 = W(i+1, a, b) if x < 1 and y < 1 else 0
        lo, hi = max(0, x+y-1), min(x, y)
        return max(h(x+y-r) + r*W11 + (x-r)*W10 + (y-r)*W01 + (1-x-y+r)*W00
                   for r in [lo + (hi-lo)*t/G for t in range(G+1)])
    return W(0, 0, 0)
random.seed(7); md = 0
for _ in range(40):
    n = random.choice([3, 4]); F = sorted(random.sample(range(1 << n), random.randint(2, 1 << n)))
    md = max(md, value(F, n)[0] - value_grid(F, n))
print("closed form minus grid (should be >= 0 and tiny):", md)
m = 0
for n in [3,4,5,6]:
    for _ in range(8):
        S = sorted(random.sample(range(n+1), random.randint(1, n+1)))
        F = [s for s in range(1<<n) if bin(s).count('1') in S]
        if len(F) < 2: continue
        m = max(m, abs(value(F, n)[0] - sym_value(n, S)[0]), abs(value(F, n, indep=True)[0] - sym_value(n, S, indep=True)[0]))
print("max |general - symmetric| over 32 families:", m)

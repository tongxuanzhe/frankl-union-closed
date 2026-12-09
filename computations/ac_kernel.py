# Along the greedy process, collect the joint law of (x_i, y_i) with its weight and the
# kernel d(x,y); report how much negative mass appears and where it comes from.
import sys, itertools
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from adaptive_coupling import h, maxfreq
from math import log
def g(x, y):
    return h(min(min(1, x + y), max(max(x, y), 0.5)))
def d(x, y): return g(x, y) - (h(x) + h(y)) / 2
def profile(F, n, order):
    F = [sum(((s >> e) & 1) << j for j, e in enumerate(order)) for s in F]
    def mem(i, pre):
        m = (1 << i) - 1; return [s for s in F if s & m == pre]
    pos = neg = 0.0; negdiag = 0.0; events = []
    level = {(0, 0): 1.0}
    for i in range(n):
        nxt = {}
        for (a, b), w in level.items():
            Ma, Mb = mem(i, a), mem(i, b)
            x = sum(s >> i & 1 for s in Ma) / len(Ma); y = sum(s >> i & 1 for s in Mb) / len(Mb)
            v = w * d(x, y)
            if v >= 0: pos += v
            else: neg += v; events.append((round(x, 3), round(y, 3), round(w, 4), a == b))
            lo, hi = max(0, x + y - 1), min(x, y); r = min(hi, max(lo, x + y - 0.5))
            a1, b1 = a | 1 << i, b | 1 << i
            for (p, q), m in [((a1, b1), r), ((a1, b), x - r), ((a, b1), y - r), ((a, b), 1 - x - y + r)]:
                if m > 1e-15: nxt[p, q] = nxt.get((p, q), 0) + w * m
        level = nxt
    return pos, neg, events
n = int(sys.argv[1]); orders = list(itertools.permutations(range(n)))
tot = withneg = 0; worstratio = 0; ex = None
for mask in range(1, 1 << (1 << n)):
    F = [s for s in range(1 << n) if mask >> s & 1]
    if len(F) < 2 or maxfreq(F, n) >= 0.5: continue
    tot += 1
    best = max((profile(F, n, o) for o in orders), key=lambda t: t[0] + t[1])
    pos, neg, ev = best
    if neg < -1e-12:
        withneg += 1
        if -neg / pos > worstratio: worstratio, ex = -neg / pos, (F, round(pos, 4), round(neg, 4), ev[:4])
print(f"n={n}: {tot} families; best order has some negative kernel mass in {withneg}; worst |neg|/pos = {worstratio:.4f}; example {ex}")

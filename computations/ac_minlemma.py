# Baseline lemma test: W(P,Q) >= min(ln|P|, ln|Q|) for all nonempty P, Q on [n] (exhaustive),
# and its support shadow |P v Q| >= min(|P|, |Q|).
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from adaptive_coupling import value2
from math import log
n = int(sys.argv[1]); U = 1 << n; TOL = 1e-9
fams = [[s for s in range(U) if m >> s & 1] for m in range(1, 1 << U)]
bad = badsupp = 0; ex = exs = None; tot = 0
for P in fams:
    for Q in fams:
        tot += 1
        t = min(log(len(P)), log(len(Q)))
        if len({a | b for a in P for b in Q}) < min(len(P), len(Q)):
            badsupp += 1; exs = exs or (P, Q)
        w = value2(P, Q, n)
        if w < t - TOL:
            bad += 1
            if ex is None or w - t < ex[0]: ex = (round(w - t, 4), P, Q)
print(f"n={n}: {tot} ordered pairs; support version fails {badsupp} {exs}; entropy version fails {bad}; worst {ex}")

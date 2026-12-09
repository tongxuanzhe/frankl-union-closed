#!/usr/bin/env python3
"""Complete SAT search for jointly absorbable sets (notes 13.21).

Question: is there a closed T in Z_k with |T| >= m, a set X in W with |X| >= r, and a complete translation-invariant
rule phi (pair {a, a+d} fires a + phi(d)) such that every pair inside S = T u X fires into T?

The rule is part of the search: one Boolean p[d][c] per class d = 1..H and option c (at least one per class).
Clause for every a, d, c:   not s_a  or  not s_{a+d}  or  not p[d][c]  or  t_{a+c},   with s = t or x.

Symmetry: for prime k and r >= 2, translation and dilation make two points of X equal to 0 and 1 (default).
With --anchor0 only 0 in X is fixed (valid for every odd k).

Usage: abs_sat.py k m r [--anchor0] [--window N] [--solver cadical195]
With --window N, phi(d) is restricted to options within distance N of an endpoint 0 or d (an incomplete search;
UNSAT then proves nothing about unrestricted phi).
Prints SAT with T, X and phi (then re-verifies by direct enumeration), or UNSAT.
"""
import sys, argparse
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

ap = argparse.ArgumentParser()
ap.add_argument('k', type=int); ap.add_argument('m', type=int); ap.add_argument('r', type=int)
ap.add_argument('--anchor0', action='store_true'); ap.add_argument('--window', type=int, default=-1); ap.add_argument('--solver', default='cadical195')
A = ap.parse_args(); k, m, r = A.k, A.m, A.r; H = (k - 1) // 2
pool = IDPool()
t = [pool.id(('t', i)) for i in range(k)]
x = [pool.id(('x', i)) for i in range(k)]
s = [pool.id(('s', i)) for i in range(k)]
p = [[pool.id(('p', d, c)) for c in range(k)] for d in range(H + 1)]
cl = []
for i in range(k):
    cl += [[-t[i], -x[i]], [-s[i], t[i], x[i]], [-t[i], s[i]], [-x[i], s[i]]]
for d in range(1, H + 1):
    allowed = [c for c in range(k) if A.window < 0 or min(min(c, k - c), min((c - d) % k, (d - c) % k)) <= A.window]
    cl.append([p[d][c] for c in allowed])
    for c in allowed:
        for a in range(k):
            cl.append([-s[a], -s[(a + d) % k], -p[d][c], t[(a + c) % k]])
cl.append([x[0]])
if not A.anchor0 and r >= 2: cl.append([x[1]])
for lits, bound in ((t, m), (x, r)):
    enc = CardEnc.atleast(lits=lits, bound=bound, vpool=pool, encoding=EncType.seqcounter)
    cl += enc.clauses
with Solver(name=A.solver, bootstrap_with=cl) as S:
    ok = S.solve()
    if not ok:
        print(f"k={k} m={m} r={r} anchor={'0' if A.anchor0 else '0,1'}: UNSAT"); sys.exit(0)
    model = set(l for l in S.get_model() if l > 0)
T = {i for i in range(k) if t[i] in model}; X = {i for i in range(k) if x[i] in model}
phi = {d: min(c for c in range(k) if p[d][c] in model) for d in range(1, H + 1)}
# independent re-check: re-pick phi(d) as any valid option and enumerate every pair of S directly
Sset = T | X
def valid(d, c): return all((a + c) % k in T for a in Sset if (a + d) % k in Sset)
assert all(valid(d, phi[d]) for d in range(1, H + 1))
full = dict(phi); full.update({k - d: (phi[d] - d) % k for d in range(1, H + 1)})
assert all((a + full[(b - a) % k]) % k in T for a in Sset for b in Sset if a != b)
print(f"k={k} m={m} r={r}: SAT  |T|={len(T)} |X|={len(X)} 2|T|>k: {2*len(T) > k}")
print("T =", ",".join(map(str, sorted(T))))
print("X =", ",".join(map(str, sorted(X))))
print("phi(1..H) =", ",".join(str(phi[d]) for d in range(1, H + 1)))

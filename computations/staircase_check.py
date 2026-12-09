#!/usr/bin/env python3
"""Independent check of the staircase construction (notes 13.22), in pure Python.

Parameters k (odd), r, a1, s, g. The rule is phi(d) = 0 on [1, a1], d on [a1+1, s-1], s on [s, g], d on (g, H].
  I     = [a1+1, top],  top = H - (r-1)(s+1)
  chain i (1 <= i <= r-1, "hosting"):  {-i - t*s : 0 <= t < i}
  chain rho (r <= rho <= a1, "long"):   {-rho - t*s : t >= 0, -rho - t*s >= -g}
  T = I u chains,  X = {0} u {-i(s+1) : 1 <= i <= r-1}
Check, class by class: for every d = 1..H, every a in S = T u X with a + d in S has a + phi(d) in T.
(The pair {a, a+d} fires a + phi(d); classes d and -d name the same pairs.)  Also report |T| and 2^r vs k+1.

Usage: staircase_check.py k r a1 s g [--free]
With --free, also list every free point of T under phi (y outside T such that T u {y} fires only into T);
then N(T) <= 2^(number of free points) for this phi.
"""
import sys
k, r, a1, s, g = map(int, sys.argv[1:6]); H = (k - 1) // 2
top = H - (r - 1) * (s + 1)
T = set(range(a1 + 1, top + 1))
for i in range(1, r):
    T |= {(-i - t * s) % k for t in range(i)}
for rho in range(r, a1 + 1):
    v = -rho
    while v >= -g:
        T.add(v % k); v -= s
X = {0} | {(-i * (s + 1)) % k for i in range(1, r)}
assert len(X) == r and not (X & T)
S = T | X
def phi(d): return 0 if d <= a1 else d if d < s else s if d <= g else d
bad = 0
for d in range(1, H + 1):
    c = phi(d)
    for a in S:
        if (a + d) % k in S and (a + c) % k not in T: bad += 1
# T closed is implied (T is a subset of S); recheck separately for the record
badT = sum(1 for d in range(1, H + 1) for a in T if (a + d) % k in T and (a + phi(d)) % k not in T)
print(f"k={k} r={r} a1={a1} s={s} g={g}: |T|={len(T)} 2|T|>k: {2*len(T) > k}  |X|={len(X)}")
print(f"  pairs of S firing outside T: {bad};  pairs of T firing outside T: {badT}")
print(f"  N(T) >= 2^r = {2**r};  N(empty) = k+1 = {k+1};  2^r > k+1: {2**r > k + 1}")
if '--free' in sys.argv:
    def phis(e):
        e %= k
        if e == 0: raise ValueError
        if e <= H: return phi(e)
        return (phi(k - e) - (k - e)) % k
    F = [y for y in range(k) if y not in T and all((y + phis(t - y)) % k in T for t in T)]
    sg = lambda v: v if v <= H else v - k
    print(f"  free points of T under phi: {len(F)}: {sorted(sg(y) for y in F)}  => N(T) <= 2^{len(F)} = {2**len(F)}")

#!/usr/bin/env python3
"""Exact (Fractions, no MILP) version of the trace bound of trace_bound_general.py.
For each positive size c computes H_c(m) exactly by enumerating minimal labelled trace families, at
every m = p - 1 needed, until H_c(m) >= w_c for every c; then
    max_P value(P) <= max_p  p * max_c (w_c - H_c(p-1)) - k     (H_c monotone in m).
For speed, H_c is evaluated only at the capacity breakpoints: H_c(m) is constant on runs of m, and the
script scans m = 0, 1, 2, ... using H_c(m) = H_c(m') whenever the minimiser found for m' has capacity >= m.
Usage: python3 trace_bound_exact.py r k [noekr]"""
import sys
from fractions import Fraction as Fr
import trace_bound_general as tg

if __name__ == "__main__":
    r, k = int(sys.argv[1]), int(sys.argv[2])
    tg.EKR = not (len(sys.argv) > 3 and sys.argv[3] == 'noekr')
    Kz = [c for c in range(r) if 2 * c > k]
    Ds = {c: tg.setup(r, k, c) for c in Kz}
    print(f"U{r},{k} exact, {'N*_Z (EKR)' if tg.EKR else 'N_Z'}; sizes {Kz}", flush=True)
    cur = {c: (None, -1) for c in Kz}          # (H value, capacity of minimiser) valid for m <= capacity
    worst = None; p = 1
    while True:
        m = p - 1; slopes = []
        for c in Kz:
            h, capv = cur[c]
            if h is None or m > capv:
                h, fam = tg.H_exact(m, Ds[c])
                if h is None: cur[c] = (None, 10**9); continue        # capacity m not reachable
                capv = sum(M for (_, _, M) in fam) if fam else 0
                cur[c] = (h, capv)
                print(f"  c={c}: H({m}) = {h}  (minimiser capacity {capv}, {len(fam)} traces)", flush=True)
            slopes.append((2 * c - k) - h)
        if not slopes: break
        b = p * max(slopes) - k
        worst = b if worst is None else max(worst, b)
        if max(slopes) <= 0: print(f"p >= {p}: H_c(p-1) >= w_c for every c"); break
        p += 1
    print(f"EXACT U{r},{k}: max_p p*max_c(w_c - H_c(p-1)) - k = {worst} (~{float(worst):.4f})  ->  "
          f"{'criterion HOLDS' if worst <= 0 else 'NOT settled'}")

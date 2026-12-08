#!/usr/bin/env python3
"""U_{9,14}, p in [26, 47]: the star bound by exact trace-family profiles (notes 12.15, Theorem 12.19).

Only one positive size, c = 8 (w = 2).  For a pattern P with p members, value(P) <= 2p - sum_C h_C - 14,
and by the star identity, for any fixed alpha in [0,1], beta = (1 - alpha)/(p - 1):
    sum_C h_C = sum_C [ alpha h_C + beta sum_{C' != C} h_{C'} ] >= p I(p),
    I(p) = min over trace families Phi (of one member C) and partner counts n_j (1 <= n_j <= M_j,
           sum n_j = p - 1) of  alpha h(Phi) + beta sum_j G_{y(j)}(n_j).
(G_y(n): least total cost of n partners in one trace class, star_bound.G_table; classes are disjoint.)
So value(P) <= 0 whenever I(p) >= 2 - 14/p.  The minimum is split by q = |Phi|:
  q <= 6 : every type profile tau (a_y traces of type y): alpha h_min(tau) + beta G_opt(tau, p)
           (h_min by CP-SAT in integers, OPTIMAL or its proven bound; G_opt by exact DP);
  q  = 7 : alpha h_7 + beta Gmin_7(p)   (h_7 = min h over 7 traces; Gmin_7 = exact DP over 7 traces);
  q >= 8 : alpha h_8 + (1 - alpha) g_min   (h monotone under adding traces; G_y(n) >= n g_min).
All arithmetic is in Fractions.  Inputs are cached in $SB_CACHE (G tables, h_7, h_8, profiles).
Usage: python3 star_final.py [pmin pmax]"""
import sys, os, pickle
from fractions import Fraction as Fr
from star_lagrange import tables
from star_types import HModel, gopt, profiles, gmin_q

r, k, c = 9, 14, 8


def load():
    Kz, Ds, Gt = tables(r, k)
    H = HModel(Ds[c], c)
    S = os.environ.get('SB_CACHE', '.')
    c6 = f"{S}/prof6_9_14.pkl"; cq = f"{S}/q6cache_{r}_{k}.pkl"
    if os.path.exists(cq):
        h7, ok7, h8, ok8, prof5 = pickle.load(open(cq, 'rb'))
    else:
        h7, ok7 = H.hmin(q=7); h8, ok8 = H.hmin(q=8)
        prof5 = [(p, *H.hmin(prof=p)) for q in range(1, 6) for p in profiles(H.types, q)
                 if all(a <= H.cnt[y] for y, a in p.items())]
        prof5 = [t for t in prof5 if t[1] is not None]
        pickle.dump((h7, ok7, h8, ok8, prof5), open(cq, 'wb'))
    if os.path.exists(c6):
        d6 = pickle.load(open(c6, 'rb'))
    else:
        d6 = {tuple(sorted(p.items())): H.hmin(prof=p, tlimit=300) for p in profiles(H.types, 6)
              if all(a <= H.cnt[y] for y, a in p.items())}
        pickle.dump(d6, open(c6, 'wb'))
    prof = [(dict(p), h, ok) for (p, h, ok) in prof5] + [(dict(key), h, ok) for key, (h, ok) in d6.items() if h is not None]
    GMIN = min(G[n] / n for G in Gt.values() for n in range(1, len(G)))
    return H, Gt, prof, h7, ok7, h8, ok8, GMIN


def main():
    pmin, pmax = (int(sys.argv[1]), int(sys.argv[2])) if len(sys.argv) > 2 else (26, 47)
    H, Gt, prof, h7, ok7, h8, ok8, GMIN = load()
    print(f"U9,14 star bound: {len(prof)} profiles (q <= 6; non-OPT {sum(1 for _, _, o in prof if not o)}, proven bounds used); "
          f"h_7 >= {h7} ({'OPT' if ok7 else 'bound'}), h_8 >= {h8} ({'OPT' if ok8 else 'bound'}), g_min = {GMIN}")
    alphas = [Fr(a, b) for b in range(2, 13) for a in range(1, b)]
    alphas = sorted(set(alphas))
    worst = None
    for p in range(pmin, pmax + 1):
        target = Fr(2) - Fr(k, p)
        g7 = gmin_q(Gt, c, H.types, H.cnt, 7, p - 1)
        gtab = [(pr, h, gopt(pr, Gt, c, p - 1)) for (pr, h, ok) in prof]
        gtab = [(pr, h, g) for (pr, h, g) in gtab if g is not None]
        best = None
        for al in alphas:
            be = (1 - al) / (p - 1)
            parts = {'q<=6': min(al * h + be * g for (pr, h, g) in gtab),
                     'q=7': al * h7 + be * g7, 'q>=8': al * h8 + (1 - al) * GMIN}
            I = min(parts.values())
            if best is None or I > best[0]: best = (I, al, parts)
        I, al, parts = best
        val = p * (2 - I) - k
        worst = val if worst is None else max(worst, val)
        arg = min(((al * h + (1 - al) / (p - 1) * g), pr) for (pr, h, g) in gtab)[1]
        print(f"p={p}: alpha={al}: I >= {I} (~{float(I):.4f}) vs target {float(target):.4f}; "
              + ', '.join(f"{kk}={float(v):.4f}" for kk, v in parts.items())
              + f"; tightest profile {sorted(arg.items())}  => value <= {val} (~{float(val):.4f}) {'OK' if val <= 0 else 'FAIL'}", flush=True)
    print(f"RESULT U9,14 p in [{pmin},{pmax}]: max value(P) <= {worst} (~{float(worst):.4f}) -> {'HOLDS on this range' if worst <= 0 else 'NOT settled'}")


if __name__ == "__main__":
    main()

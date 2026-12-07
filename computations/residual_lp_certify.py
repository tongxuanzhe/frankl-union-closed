#!/usr/bin/env python3
"""Exact certificates for the residual LP (notes section 12).
  python3 residual_lp_certify.py named          -- named closures (uniform, punctured stars, LC_W example);
                                                  U6,9 and U7,10 also with the pair-count cuts (P)
  python3 residual_lp_certify.py pickle FILE k  -- every closure in a pickle written by
                                                  counterexample_search/residual_lp_dense_sample.py
A closure counts as certified when residual_lp.certificate returns G < 1 (in exact arithmetic):
then every lattice with this Max-J closure has a maximal join-irreducible m_i with 2|up m_i| <= n."""
import sys, pickle
from itertools import combinations
sys.path.insert(0, __file__.rsplit('/', 1)[0] if '/' in __file__ else '.')
from residual_lp import certificate, residual_lp

def uniform(r, k): return [S for S in range(1 << k) if bin(S).count('1') <= r - 1] + [(1 << k) - 1]
def pstar(k):
    F = {0, (1 << k) - 1} | {1 << i for i in range(k)}
    for rr in range(1, k - 1):
        for S in combinations(range(1, k), rr - 1): F.add(1 | sum(1 << s for s in S))
    return sorted(F)
def lcw():   # notes section 11: closed sets 0, singletons, {1..5}, {0..5}, [7]
    k = 7; return sorted({0, 127} | {1 << i for i in range(k)} | {0b0111110, 0b0111111}), k

def report(name, F, k, pairs=False):
    old = residual_lp(F, k, use_resid=False, maxt=True)
    new = residual_lp(F, k, maxt=True, use_pairs=pairs)
    cert = certificate(F, k, use_pairs=pairs)
    G = None if cert is None else cert[0]
    print(f"{name}: k={k} |F|={len(F)}  fibre-LP margin={old if old is None else round(old, 6)}  "
          f"residual-LP{'+(P)' if pairs else ''} margin={new if new is None else round(new, 6)}  exact G={G}  certified={G is not None and G < 1}", flush=True)
    return G is not None and G < 1

if __name__ == "__main__":
    if sys.argv[1] == "named":
        for r, k in [(5, 7), (6, 8), (7, 9), (6, 9)]: report(f"U{r},{k}", uniform(r, k), k)
        for r, k in [(6, 9), (7, 10)]: report(f"U{r},{k}", uniform(r, k), k, pairs=True)
        for k in range(5, 11): report(f"P_{k}", pstar(k), k)
        F, k = lcw(); report("LC_W example", F, k)
    else:
        k = int(sys.argv[3]); neither, resid_only = pickle.load(open(sys.argv[2], 'rb'))
        ok = sum(1 for F in resid_only if (c := certificate(F, k)) is not None and c[0] < 1)
        print(f"{sys.argv[2]}: residual-only closures {len(resid_only)}, exactly certified {ok}; neither {len(neither)}")

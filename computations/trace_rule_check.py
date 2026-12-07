#!/usr/bin/env python3
"""Independent cross-check of the labelled trace rule (trace_bound_general.py) against a direct
computation of U_P(S) = cap_{C in P} ( cl(S u C^c) cap (C if S <= C) ) on random patterns P of a uniform
closure U_{r,k}.  For each (P, C in P) it compares the set of forced S strictly inside C (U_P(S) = S, S
nonempty) with the prediction of the rule from the labelled traces {(C & C', |C'|)}.
Usage: python3 trace_rule_check.py r k trials seed"""
import sys, random


def main(r, k, trials, seed):
    rng = random.Random(seed)
    FULL = (1 << k) - 1
    pc = lambda S: bin(S).count('1')
    cl = lambda S: S if (pc(S) <= r - 1 or S == FULL) else FULL
    pos = [S for S in range(FULL) if pc(S) <= r - 1 and 2 * pc(S) > k]
    compat = lambda A, B: (cl(FULL & ~B) & ~A) and (cl(FULL & ~A) & ~B)
    rho = lambda c2: r - 1 - k + c2
    pairs = mism = 0
    for _ in range(trials):
        P = []
        target = rng.randint(2, 12)
        for _ in range(400):
            C = rng.choice(pos)
            if C not in P and all(compat(C, D) for D in P): P.append(C)
            if len(P) >= target: break
        for C in P:
            others = [D for D in P if D != C]
            for S in range(1, FULL):
                if S & C != S or S == C: continue
                u = FULL
                for D in P:
                    u &= cl(S | (FULL & ~D)) & (D if S & D == S else FULL)
                direct = (u == S)
                # rule
                if pc(S) <= rho(pc(C)): rule = True
                else:
                    rule = False; cut = 0
                    for D in others:
                        T = C & D; c2 = pc(D)
                        if S & T == S:
                            if pc(S) <= rho(c2): rule = True; break
                            cut |= C & ~S & ~T
                        elif pc(S & T) <= rho(c2):
                            cut |= (C & ~S) & T
                    if not rule: rule = (cut == C & ~S)
                pairs += 1
                if rule != direct: mism += 1
    print(f"U{r},{k}: checked {pairs} (pattern, C, S) triples, mismatches {mism}")
    return mism


if __name__ == "__main__":
    sys.exit(1 if main(*map(int, sys.argv[1:5])) else 0)

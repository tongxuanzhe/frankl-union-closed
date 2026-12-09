# Exact option sets for run-structured T on Z_k via interval arithmetic.
# A set is a sorted list of disjoint half-open intervals [s,e) with 0 <= s < e <= k (no wrap).
import sys
def norm(iv, k):
    out = []
    for s, e in iv:
        if e - s >= k: return [(0, k)]
        s0 = s % k; e0 = s0 + (e - s)
        if e0 <= k: out.append((s0, e0))
        else: out += [(s0, k), (0, e0 - k)]
    out.sort(); m = []
    for s, e in out:
        if m and s <= m[-1][1]: m[-1] = (m[-1][0], max(m[-1][1], e))
        else: m.append((s, e))
    return m
def inter(A, B):
    i = j = 0; out = []
    while i < len(A) and j < len(B):
        s = max(A[i][0], B[j][0]); e = min(A[i][1], B[j][1])
        if s < e: out.append((s, e))
        if A[i][1] < B[j][1]: i += 1
        else: j += 1
    return out
def shift(A, t, k): return norm([(s + t, e + t) for s, e in A], k)
def circ_runs(A, k):   # merge wrap-around run for containment tests
    if len(A) >= 2 and A[0][0] == 0 and A[-1][1] == k: return [(A[-1][0], A[0][1] + k)] + A[1:-1]
    return list(A)
def valid_c(L, T, k):
    # c with L + c subset T: each run of L (circular) must land inside one circular run of T
    C = [(0, k)]
    for s, e in circ_runs(L, k):
        lam = e - s; opts = []
        for u, v in circ_runs(T, k):
            if v - u >= lam:   # c in [u - s, v - e]
                opts.append((u - s, v - e + 1))
        C = inter(C, norm(opts, k)) if opts else []
        if not C: return []
    return C
def options(T, y, d, k):
    S = norm(T + [(y, y + 1)], k)
    L = inter(S, shift(S, -d, k))
    return valid_c(L, T, k)
def separating(T, y1, y2, k, classes):
    out = []
    for d in classes:
        if not inter(options(T, y1, d, k), options(T, y2, d, k)): out.append(d)
    return out
if __name__ == '__main__':
    h, l1, l2, l3, g1, g2, g3, i = map(int, sys.argv[1:9]); k = 2*h + 1
    E = [0, l1, l1+g1, l1+g1+l2, l1+g1+l2+g2, l1+g1+l2+g2+l3, k]
    T = norm([(E[1], E[2]), (E[3], E[4]), (E[5], E[6])], k)
    sep = separating(T, i, i + 1, k, range(1, h + 1))
    print('k', k, 'separating classes:', len(sep), sep[:40])

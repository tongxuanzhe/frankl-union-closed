# Produce an explicit complete rule system phi(d), d = 1..H, closing T and freeing every y in F simultaneously,
# then verify it independently by direct enumeration of all pairs.
import sys
k = int(sys.argv[1]); runs = list(map(int, sys.argv[2].split(','))); F = list(map(int, sys.argv[3].split(',')))
W = set()
for j in range(0, len(runs), 2): W |= {(runs[j] + t) % k for t in range(runs[j+1])}
T = set(range(k)) - W; H = (k - 1) // 2
phi = {}
for d in range(1, H + 1):
    for c in range(k):
        if all(((x + c) % k in T) for S in [T | {y} for y in F] for x in S if (x + d) % k in S):
            phi[d] = c; break
    else: print('no common option for class', d); sys.exit(1)
# independent verification: pair {a, a+d} fires a + phi(d); check T closed and each T u {y} fires only into T
def fires_inside(S):
    for a in S:
        for d in range(1, H + 1):
            if (a + d) % k in S and (a + phi[d]) % k not in T: return False
    return True
print('k', k, '|T|', len(T), '> k/2:', 2 * len(T) > k)
print('T closed:', fires_inside(T), '; free points', F, ':', [fires_inside(T | {y}) for y in F])
print('phi =', ','.join(str(phi[d]) for d in range(1, H + 1)))

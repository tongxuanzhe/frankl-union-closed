// Independent check: for every nonempty family P of 4-subsets of {0..6} with C|C' != 127 for all
// C,C' in P, with K = closure of P under intersection,
//   20p - 140 - 5*u1 - 6*u2 - 5*u3 <= 0,  u_t = #{(S,C): C in P, S in K, S proper subset of C, |S|=t}.
// Enumeration: iterate over all 2^35 subsets? too many; instead grow families in increasing index order
// keeping a bitmask of still-compatible quads (standard clique enumeration).
#include <cstdio>
#include <cstdint>
#include <vector>
#include <algorithm>
int Q[35]; uint64_t comp[35]; long long fams = 0; int best = -1000000; int bestP = 0;
static int eval(const std::vector<int>& P) {
  // K = intersection closure, kept as a 128-bit presence table
  bool inK[128] = {false}; std::vector<int> K;
  for (int c : P) if (!inK[c]) { inK[c] = true; K.push_back(c); }
  for (size_t i = 0; i < K.size(); i++) for (int c : P) { int x = K[i] & c; if (!inK[x]) { inK[x] = true; K.push_back(x); } }
  int u[4] = {0, 0, 0, 0};
  for (int c : P) for (int s : K) if ((s & c) == s && s != c) u[__builtin_popcount(s)]++;
  return 20 * (int)P.size() - 140 - 5 * u[1] - 6 * u[2] - 5 * u[3];
}
static void rec(uint64_t cand, std::vector<int>& P) {
  while (cand) {
    int j = __builtin_ctzll(cand); cand &= cand - 1;
    P.push_back(Q[j]); fams++;
    int v = eval(P); if (v > best) { best = v; bestP = P.size(); }
    rec(cand & comp[j], P);
    P.pop_back();
  }
}
int main() {
  int n = 0; for (int m = 0; m < 128; m++) if (__builtin_popcount(m) == 4) Q[n++] = m;
  for (int i = 0; i < 35; i++) { comp[i] = 0; for (int j = 0; j < 35; j++) if ((Q[i] | Q[j]) != 127) comp[i] |= 1ULL << j; }
  std::vector<int> P; rec((1ULL << 35) - 1, P);
  printf("families %lld, max of 20p-140-5u1-6u2-5u3 = %d (i.e. %g), at |P| = %d\n", fams, best, best / 20.0, bestP);
}

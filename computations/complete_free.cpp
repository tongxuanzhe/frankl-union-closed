// Complete translation-invariant rule systems on Z_k (k odd): every pair {a, a+d} fires a + phi(d),
// phi(-d) = phi(d) - d, phi defined on all d != 0. For every T with |T| >= (k+1)/2 (up to rotation) and every
// complete system closing T (DFS with closure pruning), compute
//   Z0 = basin of 0 (d whose phi-orbit reaches 0),  U = Z_k \ ({0} u Z0)  (notes 13.17, Cor. 13.34),
//   free points y (T - y phi-closed; Lemma 13.33).
// Reports, per |T|: number of (T, system) pairs, max |U|, max number of free points, and whether every free point
// satisfies T - y = U. Usage: ./complete_free k
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <set>
#include <functional>
using namespace std;
typedef uint32_t u32;
int k; u32 FULL;
u32 rot(u32 m, int s) { s = ((s % k) + k) % k; if (!s) return m; return ((m << s) | (m >> (k - s))) & FULL; }
int main(int argc, char **argv) {
  k = atoi(argv[1]); FULL = (1u << k) - 1; int H = (k - 1) / 2;
  set<u32> reps;
  for (u32 m = 1; m < FULL; m += 2) { if (2 * __builtin_popcount(m) <= k) continue; u32 b = m; for (int s = 1; s < k; s++) b = min(b, rot(m, s)); reps.insert(b); }
  vector<long long> pairs(k + 1, 0), withFree(k + 1, 0), notU(k + 1, 0); vector<int> maxU(k + 1, -1), maxFree(k + 1, 0);
  long long total = 0;
  for (u32 T : reps) {
    int sz = __builtin_popcount(T);
    vector<int> phi(k, -1);
    auto classOK = [&](int d) {
      for (int t = 0; t < k; t++) if ((T >> t & 1) && (T >> ((t + d) % k) & 1)) if (!(T >> ((t + phi[d]) % k) & 1)) return false;
      return true;
    };
    function<void(int)> rec = [&](int i) {
      if (i > H) {
        total++; pairs[sz]++;
        // basin of 0
        u32 Z0 = 0; bool ch = true;
        for (int d = 1; d < k; d++) if (phi[d] == 0) Z0 |= 1u << d;
        while (ch) { ch = false; for (int d = 1; d < k; d++) if (!(Z0 >> d & 1) && phi[d] != 0 && (Z0 >> phi[d] & 1)) { Z0 |= 1u << d; ch = true; } }
        u32 U = FULL & ~1u & ~Z0; int uz = __builtin_popcount(U);
        if (uz > maxU[sz]) maxU[sz] = uz;
        int nf = 0;
        for (int y = 0; y < k; y++) if (!(T >> y & 1)) {
          u32 A = rot(T, -y); bool ok = true;
          for (int d = 1; d < k && ok; d++) if ((A >> d & 1) && !(A >> phi[d] & 1)) ok = false;
          if (ok) { nf++; if (A != U) notU[sz]++; }
        }
        if (nf) withFree[sz]++;
        if (nf > maxFree[sz]) maxFree[sz] = nf;
        return;
      }
      for (int c = 0; c < k; c++) {
        phi[i] = c; phi[k - i] = ((c - i) % k + k) % k;
        if (classOK(i) && classOK(k - i)) rec(i + 1);
      }
      phi[i] = phi[k - i] = -1;
    };
    rec(1);
  }
  printf("k = %d: %zu rotation classes of T with |T| > k/2, %lld complete (T, system) pairs\n", k, reps.size(), total);
  for (int s = (k + 1) / 2; s < k; s++) if (pairs[s])
    printf("  |T| = %2d: %lld pairs, max |U| = %d, pairs with a free point %lld, max free points %d, free y with T - y != U: %lld\n",
           s, pairs[s], maxU[s], withFree[s], maxFree[s], notU[s]);
}

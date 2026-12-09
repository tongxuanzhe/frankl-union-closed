// Exact per-T analysis of the "at most one free point" proposition for complete systems (notes 13.18).
// Z_k, k odd; complete translation-invariant single-target rules phi. Closure of T and freeness of y are conditions
// on each class d separately:
//   K(d)     = {c : L_d(T) + c subset T},  L_d(T) = T cap (T - d)             (options closing T)
//   O(y, d)  = {c in K(d) : (y+d in T => y+c in T) and (y-d in T => y-d+c in T)}  (options also freeing y)
// y is *freeable* iff O(y, d) != {} for every class d; y1, y2 are *compatible* iff O(y1, d) cap O(y2, d) != {} for
// every d. Then the proposition "|T| > k/2 => at most one free point" is equivalent to: no two freeable points of
// such a T are compatible. This program decides it exactly for every T (up to rotation) with |T| > k/2, and records
// which classes separate freeable pairs (in particular whether d = +-(y2 - y1) does). Usage: ./free_sep k
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <map>
#include <set>
using namespace std;
typedef uint64_t u64;
int k; u64 FULL;
u64 rot(u64 m, int s) { s = ((s % k) + k) % k; if (!s) return m; return ((m << s) | (m >> (k - s))) & FULL; }
int main(int argc, char **argv) {
  k = atoi(argv[1]); FULL = (k == 64) ? ~0ULL : ((1ULL << k) - 1); int H = (k - 1) / 2;
  long long classes = 0, compatible = 0, pairsSep = 0, pairsSepByE = 0, pairsOnlyE = 0;
  map<int, long long> freeableHist; map<int, long long> sizeWithFreeable;
  vector<u64> Kd(H + 1);
  for (u64 m = 1; m < FULL; m += 2) {
    int sz = __builtin_popcountll(m); if (2 * sz <= k) continue;
    bool isRep = true; for (int s = 1; s < k && isRep; s++) { u64 r = rot(m, s); if ((r & 1) && r < m) isRep = false; }
    if (!isRep) continue;
    classes++;
    u64 T = m;
    for (int d = 1; d <= H; d++) {
      u64 L = T & rot(T, -d);   // x with x, x+d in T
      u64 K = FULL;
      for (u64 r = L; r; r &= r - 1) K &= rot(T, -__builtin_ctzll(r));   // c with l + c in T
      Kd[d] = K;
    }
    vector<int> W; for (int y = 0; y < k; y++) if (!(T >> y & 1)) W.push_back(y);
    int nW = W.size();
    vector<vector<u64>> O(nW, vector<u64>(H + 1));
    vector<int> freeable;
    for (int i = 0; i < nW; i++) {
      int y = W[i]; bool ok = true;
      for (int d = 1; d <= H; d++) {
        u64 o = Kd[d];
        if (T >> ((y + d) % k) & 1) o &= rot(T, -y);          // y + c in T
        if (T >> ((y - d + k) % k) & 1) o &= rot(T, -(y - d)); // y - d + c in T
        O[i][d] = o; if (!o) ok = false;
      }
      if (ok) freeable.push_back(i);
    }
    if (getenv("SHOW")) for (int i : freeable) {
      int y = W[i]; u64 A = rot(T, -y); int full = 0, empty = 0;
      printf("T %llx |T| %d y %d  T-y:", (unsigned long long)T, sz, y); for (int x = 0; x < k; x++) if (A >> x & 1) printf(" %d", x);
      printf("  hard classes (y+-d in T):");
      for (int d = 1; d <= H; d++) { bool p = A >> d & 1, q = A >> (k - d) & 1; if (p && q) { full++; printf(" %d{K", d); for (int c = 0; c < k; c++) if (Kd[d] >> c & 1) printf(",%d", c); printf(";O"); for (int c = 0; c < k; c++) if (O[i][d] >> c & 1) printf(",%d", c); printf("}"); } if (!p && !q) empty++; }
      int bestRun = 0, bestD = 0;   // longest arithmetic progression of T (longest run of the step-d word)
      for (int d = 1; d <= H; d++) { int best = 0; for (int st = 0; st < k; st++) { int L = 0; while (L < k && (T >> ((st + (long long)L * d) % k) & 1)) L++; best = max(best, L); } if (best > bestRun) { bestRun = best; bestD = d; } }
      int bestArc = k, arcD = 0;   // shortest arithmetic progression (arc in the step-d order) containing W
      for (int d = 1; d <= H; d++) { int maxGap = 0; // longest run of T in the step-d order = k - shortest arc covering W
        for (int st = 0; st < k; st++) { int L = 0; while (L < k && (T >> ((st + (long long)L * d) % k) & 1)) L++; maxGap = max(maxGap, L); }
        if (k - maxGap < bestArc) { bestArc = k - maxGap; arcD = d; } }
      int bcl = 0; for (int d = 1; d <= H; d++) if (Kd[d] & ~(1ULL | (1ULL << d))) bcl++;
      printf("  betweenness classes b %d (m - H = %d)", bcl, sz - H);
      printf("  full %d empty %d  longestAP %d (step %d)  |W| %d  shortest arc covering W %d (step %d)\n", full, empty, bestRun, bestD, k - sz, bestArc, arcD);
    }
    freeableHist[freeable.size()]++;
    if (!freeable.empty()) sizeWithFreeable[sz]++;
    for (size_t a = 0; a < freeable.size(); a++) for (size_t b = a + 1; b < freeable.size(); b++) {
      int i = freeable[a], j = freeable[b]; int e = ((W[j] - W[i]) % k + k) % k; int ec = min(e, k - e);
      int nsep = 0; bool byE = false;
      for (int d = 1; d <= H; d++) if (!(O[i][d] & O[j][d])) { nsep++; if (d == ec) byE = true; }
      if (!nsep) { compatible++; printf("COMPATIBLE T %llx y1 %d y2 %d\n", (unsigned long long)T, W[i], W[j]); }
      else { pairsSep++; if (byE) pairsSepByE++; if (byE && nsep == 1) pairsOnlyE++; }
      if (getenv("PAIRS")) {
        printf("PAIR T"); for (int x = 0; x < k; x++) if (T >> x & 1) printf(" %d", x);
        printf(" | y1 %d y2 %d e %d | separating classes:", W[i], W[j], ec);
        for (int d = 1; d <= H; d++) if (!(O[i][d] & O[j][d])) printf(" %d", d);
        printf("\n");
      }
    }
  }
  printf("k = %d: %lld rotation classes of T with |T| > k/2\n", k, classes);
  printf("  freeable points per T:"); for (auto &p : freeableHist) printf(" %d:%lld", p.first, p.second); printf("\n");
  printf("  sizes |T| of T with a freeable point:"); for (auto &p : sizeWithFreeable) printf(" %d:%lld", p.first, p.second); printf("\n");
  printf("  freeable pairs: %lld separated (%lld by the class of y2 - y1, %lld only by it), %lld COMPATIBLE\n", pairsSep, pairsSepByE, pairsOnlyE, compatible);
}

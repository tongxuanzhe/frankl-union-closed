// Independent second check of the per-class freeability analysis (first program: free_sep.cpp), notes 13.18.
// Complete single-target translation-invariant rule systems on Z_k (k odd). By Lemma 13.37 (per-class
// decoupling) the proposition "a closed T with |T| > k/2 has at most one free point" is equivalent to:
//   no two points y1 != y2 outside T are *compatible*, i.e. for every class d there is an offset c such that every
//   d-pair {x, x+d} inside S = T + {y1, y2}, other than {y1, y2} itself, fires x + c inside T.
// A single point is *freeable* if the same holds with S = T + {y}.
// Method (different from free_sep): no bit masks for K_T(d); every offset c in Z_k is tested by an explicit loop over
// the pairs of S; T is enumerated over rotation classes represented by the lexicographically LARGEST rotation.
// Usage: ./free_check2 k
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
using namespace std;
int k;
static bool classOK(const vector<char> &inS, const vector<char> &inT, int d, int y1, int y2) {
  // exists c: for all x with x, x+d in S (pair != {y1, y2}): x + c in T
  for (int c = 0; c < k; c++) {
    bool ok = true;
    for (int x = 0; x < k && ok; x++) {
      int z = (x + d) % k;
      if (!inS[x] || !inS[z]) continue;
      if ((x == y1 && z == y2) || (x == y2 && z == y1)) continue;
      if (!inT[(x + c) % k]) ok = false;
    }
    if (ok) return true;
  }
  return false;
}
int main(int argc, char **argv) {
  k = atoi(argv[1]); int H = (k - 1) / 2; uint64_t FULL = (1ULL << k) - 1;
  auto rot = [&](uint64_t m, int s) -> uint64_t { s %= k; if (!s) return m; return ((m << s) | (m >> (k - s))) & FULL; };
  long long classes = 0, withFreeable = 0, twoFreeable = 0, compatible = 0, maxFreeable = 0;
  vector<char> inT(k), inS(k);
  for (uint64_t m = 1; m < FULL; m++) {
    int sz = __builtin_popcountll(m); if (2 * sz <= k) continue;
    bool rep = true; for (int s = 1; s < k && rep; s++) if (rot(m, s) > m) rep = false;
    if (!rep) continue;
    classes++;
    for (int i = 0; i < k; i++) inT[i] = m >> i & 1;
    vector<int> fr;
    for (int y = 0; y < k; y++) if (!inT[y]) {
      inS = inT; inS[y] = 1; bool ok = true;
      for (int d = 1; d <= H && ok; d++) if (!classOK(inS, inT, d, -1, -1)) ok = false;
      if (ok) fr.push_back(y);
    }
    if (!fr.empty()) withFreeable++;
    if (fr.size() >= 2) twoFreeable++;
    if ((long long)fr.size() > maxFreeable) maxFreeable = fr.size();
    for (size_t a = 0; a < fr.size(); a++) for (size_t b = a + 1; b < fr.size(); b++) {
      inS = inT; inS[fr[a]] = 1; inS[fr[b]] = 1; bool ok = true;
      for (int d = 1; d <= H && ok; d++) if (!classOK(inS, inT, d, fr[a], fr[b])) ok = false;
      if (ok) { compatible++; printf("COMPATIBLE T %llx y1 %d y2 %d\n", (unsigned long long)m, fr[a], fr[b]); }
    }
  }
  printf("k = %d: %lld rotation classes with |T| > k/2; with a freeable point %lld, with >= 2: %lld, max %lld; compatible pairs %lld\n",
         k, classes, withFreeable, twoFreeable, maxFreeable, compatible);
}

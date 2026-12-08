// Search for (TF) violations in block hub designs (notes 13.12).
//
// Block hub model: hubs 0..k-1, hub i above a private block of r atoms; an atom pair across blocks i != j fires the
// hubs in f(i, j) (a set, possibly empty, possibly containing i or j). With w = 2^r - 1 the fibres are
//     N(Z) = sum over W with Z subset W, f(W) subset Z of w^{|W \ Z|},     f(W) = union of f(i, j), i != j in W.
// For large r the top family is decided by the leading coefficients: phi(W) = |W| - |f(W)| over f-closed W
// (f(W) subset W), phi* = max phi, and c(Z) = #{W : phi(W) = phi*, f(W) = Z}. The tropical top family A0 is
// argmax c. (Ties in c are broken by lower coefficients in the real lattice; the search ignores that.)
// (TF) is violated (Theorem 13.7) if every hub lies in more than half of the members of the top family.
// Score = min over hubs of the fraction of A0 containing the hub. Success criterion (predefined): score > 1/2,
// then recheck exactly with block_tf_check.py. Stop: time budget.
// Modes: circ (f translation invariant on Z_k: f(a, a+d) = a + Phi(d), Phi(k-d) = Phi(d) - d) or gen (arbitrary).
// Usage: ./tropical_hub k circ|gen seconds seed [maxTargets]
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <random>
#include <chrono>
#include <unordered_map>
#include <algorithm>
using namespace std;
typedef uint32_t u32;
static int k, maxT = 1;
static bool circ;
static vector<u32> T;

static u32 rotl(u32 m, int s) { s = ((s % k) + k) % k; u32 full = (k == 32) ? ~0u : ((1u << k) - 1); return ((m << s) | (m >> (k - s))) & full; }

struct Res { int phistar; double score; int topsize; long long cmax; double meanZ; };

static Res evaluate(const vector<vector<u32>> &f, bool verbose = false) {
  size_t full = (size_t)1 << k;
  int phistar = -1;
  for (size_t W = 1; W < full; W++) {
    int x = __builtin_ctz((u32)W); u32 R = (u32)W & ((u32)W - 1); u32 v = T[R];
    for (u32 r = R; r; r &= r - 1) v |= f[x][__builtin_ctz(r)];
    T[W] = v;
    if (v & ~(u32)W) continue;
    int ph = __builtin_popcount((u32)W) - __builtin_popcount(v);
    if (ph > phistar) phistar = ph;
  }
  if (phistar < 0) phistar = 0;
  unordered_map<u32, long long> c;
  for (size_t W = 0; W < full; W++) { u32 v = T[W]; if (v & ~(u32)W) continue; if (__builtin_popcount((u32)W) - __builtin_popcount(v) == phistar) c[v]++; }
  long long cmax = 0; for (auto &kv : c) cmax = max(cmax, kv.second);
  vector<u32> A; for (auto &kv : c) if (kv.second == cmax) A.push_back(kv.first);
  double mn = 1.0, sz = 0;
  for (u32 Z : A) sz += __builtin_popcount(Z);
  for (int h = 0; h < k; h++) { int cnt = 0; for (u32 Z : A) if (Z >> h & 1) cnt++; mn = min(mn, (double)cnt / A.size()); }
  if (verbose) { sort(A.begin(), A.end()); printf("  top family (%zu):", A.size()); for (size_t i = 0; i < A.size() && i < 12; i++) printf(" %x", A[i]); printf("\n"); }
  return {phistar, mn, (int)A.size(), cmax, sz / A.size() / k};
}

int main(int argc, char **argv) {
  k = atoi(argv[1]); circ = string(argv[2]) == "circ"; double secs = atof(argv[3]); int seed = atoi(argv[4]);
  if (argc > 5) maxT = atoi(argv[5]);
  T.assign((size_t)1 << k, 0);
  mt19937 rng(seed);
  auto t0 = chrono::steady_clock::now();
  auto elapsed = [&]() { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
  auto randMask = [&]() { u32 m = 0; int nt = rng() % (maxT + 1); if (nt == 0 && rng() % 3) nt = 1; for (int i = 0; i < nt; i++) m |= 1u << (rng() % k); return m; };
  // circulant parameters Phi[d], d = 1..k-1, with Phi[k-d] = rot(Phi[d], -d)
  vector<u32> Phi(k, 0);
  auto setd = [&](int d, u32 m) { Phi[d] = m; Phi[k - d] = rotl(m, -d); };
  auto build = [&](vector<vector<u32>> &f) {
    if (!circ) return;
    for (int a = 0; a < k; a++) for (int d = 1; d < k; d++) f[a][(a + d) % k] = rotl(Phi[d], a);
  };
  double best = -1; long long evals = 0;
  while (elapsed() < secs) {
    vector<vector<u32>> f(k, vector<u32>(k, 0));
    if (circ) { for (int d = 1; 2 * d <= k; d++) { u32 m = randMask(); if (2 * d == k) { m = rotl(m, 0); /* self-paired: need m = rot(m,-d) */ m |= rotl(m, -d); } setd(d, m); } build(f); }
    else for (int a = 0; a < k; a++) for (int b = a + 1; b < k; b++) f[a][b] = f[b][a] = randMask();
    Res cur = evaluate(f); evals++;
    for (int it = 0; it < 300 && elapsed() < secs; it++) {
      auto oldf = f; auto oldPhi = Phi;
      if (circ) { int d = 1 + rng() % (k / 2); u32 m = (rng() % 2) ? (Phi[d] ^ (1u << (rng() % k))) : randMask(); if (2 * d == k) m |= rotl(m, -d); if (__builtin_popcount(m) > maxT) m = 1u << (rng() % k); setd(d, m); build(f); }
      else { int a = rng() % k, b; do b = rng() % k; while (b == a); u32 m = (rng() % 2) ? (f[a][b] ^ (1u << (rng() % k))) : randMask(); if (__builtin_popcount(m) > maxT) m = 1u << (rng() % k); f[a][b] = f[b][a] = m; }
      Res r = evaluate(f); evals++;
      double key = r.score + 1e-3 * r.meanZ, ck = cur.score + 1e-3 * cur.meanZ;
      if (key >= ck) { cur = r;
        if (key > best) { best = key;
          printf("[%.0fs, %lld evals] score %.4f (mean |Z|/k %.4f)  phi* %d  |A0| %d  c %lld\n", elapsed(), evals, r.score, r.meanZ, r.phistar, r.topsize, r.cmax);
          if (circ) { printf("  Phi(1..%d):", k / 2); for (int d = 1; 2 * d <= k; d++) printf(" %x", Phi[d]); printf("\n"); }
          else { printf("  f:"); for (int a = 0; a < k; a++) for (int b = a + 1; b < k; b++) printf(" %x", f[a][b]); printf("\n"); }
          evaluate(f, true);
          if (r.score > 0.5) printf("FOUND tropical (TF) violation candidate\n");
          fflush(stdout); }
      } else { f = oldf; Phi = oldPhi; }
    }
  }
  printf("done: %lld evaluations, best score %.4f\n", evals, best);
}

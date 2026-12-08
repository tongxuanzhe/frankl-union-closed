// Translation-invariant private-atom hub designs: search for (TF) violations (notes 13.12).
//
// Hubs 0..k-1 on Z_k, hub a above its private atom x_a. The pair {x_a, x_{a+d}} fires the hubs a + Phi(d) (a mask of
// offsets; endpoints 0 and d allowed, empty allowed), with Phi(k-d) = Phi(d) - d for consistency. Then
//     N(Z) = #{S subset Z_k : Z subset S, t(S) subset Z},   t(S) = union of the targets of pairs in S.
// The design is invariant under translation, so the top family A is too, and every hub lies in the fraction
// mean_{Z in A} |Z| / k of the top family. Theorem 13.7 is tested exactly (first non-zero level sums s_h(v); by
// symmetry the same for every hub). Also reported: F_t = sum_{Z containing 0} N^t / sum N^t, the Frankl ratio of
// the fibre power L^{x t}, for t = 1 (Frankl on L itself) and large t.
// Designs whose closure has an extreme hub are discarded (Lemma 2.13). Objective: max(top-family fraction, F_1, F_64).
// Success criterion (predefined): exact Theorem 13.7 violation (or F_t > 1/2), rechecked independently with
// gadget_lattices.py. Stop: time budget.
// Mode big: objective R = mean top-member size + (largest N among larger sets) / N_max (a curriculum: it rises as
// larger sets enter the top family; R > k/2 with sign > 0 is the target). Usage: ./circ_tf k seconds seed [maxTargets [big]]
//     or     ./circ_tf k eval Phi(1) ... Phi(k/2)   (hex masks)
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <random>
#include <chrono>
#include <map>
#include <cmath>
#include <algorithm>
#include <string>
using namespace std;
typedef uint32_t u32;
static int k, maxT = 1;
static u32 FULL;
static u32 rotl(u32 m, int s) { s = ((s % k) + k) % k; if (!s) return m; return ((m << s) | (m >> (k - s))) & FULL; }

struct Res { double meanfrac, F1, Finf; int sign; long long Nmax; int topsize; long long n; double R; };
static bool BIG = false;
static vector<u32> T; static vector<long long> N;

static Res evaluate(const vector<u32> &Phi) {
  vector<vector<u32>> f(k, vector<u32>(k, 0));
  for (int a = 0; a < k; a++) for (int d = 1; d < k; d++) f[a][(a + d) % k] = rotl(Phi[d], a);
  size_t full = (size_t)1 << k;
  fill(N.begin(), N.end(), 0);
  for (size_t S = 1; S < full; S++) { int x = __builtin_ctz((u32)S); u32 R = (u32)S & ((u32)S - 1); u32 v = T[R]; for (u32 r = R; r; r &= r - 1) v |= f[x][__builtin_ctz(r)]; T[S] = v; }
  for (size_t S = 0; S < full; S++) {
    u32 t = T[S]; if (t & ~(u32)S) continue;
    u32 fr = (u32)S & ~t, sub = fr;
    while (true) { N[t | sub]++; if (!sub) break; sub = (sub - 1) & fr; }
  }
  long long Nmax = 0, n = 0; for (size_t Z = 0; Z < full; Z++) { Nmax = max(Nmax, N[Z]); n += N[Z]; }
  double sz = 0; int cnt = 0; map<long long, long long, greater<long long>> lev;   // level -> s_0(v)
  double F1u = 0, Fiu = 0, Fit = 0;
  for (size_t Z = 0; Z < full; Z++) if (N[Z]) {
    lev[N[Z]] += (Z & 1) ? 1 : -1;
    if (N[Z] == Nmax) { sz += __builtin_popcount((u32)Z); cnt++; }
    if (Z & 1) F1u += N[Z];
    double v = pow((double)N[Z] / Nmax, 64); Fit += v; if (Z & 1) Fiu += v;
  }
  int sign = 0; for (auto &kv : lev) if (kv.second) { sign = kv.second > 0 ? 1 : -1; break; }
  // By translation invariance every hub lies in the fraction mean_{Z in A} |Z| / k of the top members; if all top
  // members have more than k/2 hubs, that is a Theorem 13.7 violation.
  long long big = 0, small = 0; for (size_t Z = 0; Z < full; Z++) { int c = __builtin_popcount((u32)Z); if (2 * c > k) big = max(big, N[Z]); else small = max(small, N[Z]); }
  // curriculum key for mode big: mean size of the top members plus (best N among larger sets) / N_max
  int smax = 0; for (size_t Z = 0; Z < full; Z++) if (N[Z] == Nmax) smax = max(smax, __builtin_popcount((u32)Z));
  long long nxt = 0; for (size_t Z = 0; Z < full; Z++) if (__builtin_popcount((u32)Z) > smax) nxt = max(nxt, N[Z]);
  double R = sz / cnt + (double)nxt / Nmax;
  (void)big; (void)small;
  return {sz / cnt / k, F1u / n, Fiu / Fit, sign, Nmax, cnt, n, R};
}

int main(int argc, char **argv) {
  k = atoi(argv[1]);
  if (string(argv[2]) == "eval") {   // ./circ_tf k eval Phi(1) .. Phi(k/2) in hex: evaluate one design
    FULL = (k == 32) ? ~0u : ((1u << k) - 1); T.assign((size_t)1 << k, 0); N.assign((size_t)1 << k, 0);
    vector<u32> Phi(k, 0);
    for (int d = 1; 2 * d <= k; d++) { u32 m = strtoul(argv[2 + d], 0, 16); if (2 * d == k) m |= rotl(m, -d); Phi[d] = m; Phi[k - d] = rotl(m, -d); }
    Res r = evaluate(Phi);
    printf("R %.4f  top-family fraction %.4f  F_64 %.4f  F_1 %.4f  sign %d  Nmax %lld N(empty) %lld |A| %d n %lld\n", r.R, r.meanfrac, r.Finf, r.F1, r.sign, r.Nmax, N[0], r.topsize, r.n);
    return 0;
  }
  double secs = atof(argv[2]); int seed = atoi(argv[3]); if (argc > 4) maxT = atoi(argv[4]); BIG = argc > 5 && string(argv[5]) == "big";
  FULL = (k == 32) ? ~0u : ((1u << k) - 1);
  T.assign((size_t)1 << k, 0); N.assign((size_t)1 << k, 0);
  mt19937 rng(seed);
  auto t0 = chrono::steady_clock::now();
  auto elapsed = [&]() { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
  vector<u32> Phi(k, 0);
  auto setd = [&](int d, u32 m) { if (2 * d == k) m |= rotl(m, -d); Phi[d] = m; Phi[k - d] = rotl(m, -d); };
  auto randMask = [&]() { u32 m = 0; int nt = (rng() % 6 == 0) ? 0 : 1 + rng() % maxT; for (int i = 0; i < nt; i++) m |= 1u << (rng() % k); return m; };
  double best = -1; long long evals = 0;
  while (elapsed() < secs) {
    for (int d = 1; 2 * d <= k; d++) setd(d, randMask());
    Res cur = evaluate(Phi); evals++; double curKey = -1;
    for (int it = 0; it < 500 && elapsed() < secs; it++) {
      auto old = Phi; int d = 1 + rng() % (k / 2);
      u32 m = (rng() % 2) ? (Phi[d] ^ (1u << (rng() % k))) : randMask();
      if (__builtin_popcount(m) > maxT) m = 1u << (rng() % k);
      setd(d, m);
      Res r = evaluate(Phi); evals++;
      // Lemma 2.13 (C = {0}): if hub 0 is not in cl(Z_k - 0), it satisfies Frankl in every fibre power, so (TF)
      // cannot fail. In this model that means: some Phi(d) must contain an offset other than 0 and d.
      bool third = false; for (int e = 1; e < k; e++) if (Phi[e] & ~((1u << 0) | (1u << e))) third = true;
      double key = third ? (BIG ? r.R : max({r.meanfrac, r.Finf, r.F1})) : -1, ck = curKey;
      if (r.sign > 0 || r.F1 > 0.5) { printf("FOUND: sign %d F1 %.4f  Phi(1..%d):", r.sign, r.F1, k / 2); for (int e = 1; 2 * e <= k; e++) printf(" %x", Phi[e]); printf("\n"); fflush(stdout); }
      if (key >= ck) { cur = r; curKey = key;
        if (key > best) { best = key;
          printf("[%.0fs, %lld evals] R %.4f  top-family fraction %.4f  F_64 %.4f  F_1 %.4f  sign %d  Nmax %lld |A| %d n %lld  Phi(1..%d):", elapsed(), evals, r.R, r.meanfrac, r.Finf, r.F1, r.sign, r.Nmax, r.topsize, r.n, k / 2);
          for (int e = 1; 2 * e <= k; e++) printf(" %x", Phi[e]); printf("\n"); fflush(stdout); }
      } else Phi = old;
    }
  }
  printf("done: %lld evaluations, best %.4f\n", evals, best);
}

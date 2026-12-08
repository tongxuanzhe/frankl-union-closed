// Translation-invariant hub designs on Z_p (notes 13.10): a direct test of H1 / H1'' / V3m.
//
// Hubs 0..p-1, each above one private atom x_h. The pair {x_a, x_{a+d}} fires the hub a + phi(d) (mod p),
// or nothing when phi(d) = NONE. For unordered pairs this needs phi(-d) = phi(d) - d. The design is invariant
// under translation, a group transitive on the hubs. So the top family is translation invariant, and
//     H1 (hence H1'' and V3m) fails  <=>  some non-empty Z has N(Z) >= N(empty),
// where N(Z) = #{S subset of Z_p : Z subset of S, tgt(S) subset of Z} (hub model, notes 13.10).
// By translation it suffices to look at Z containing 0. This program evaluates all Z containing 0 with
// |Z| <= ZMAX, and N(empty), from one pass over the 2^p sets S. tgt(S) is computed incrementally.
// It hill-climbs on phi to maximise R = max_{0 in Z, |Z| <= ZMAX} N(Z) / N(empty).
// Success criterion (predefined): R >= 1 (then H1 fails; the design is printed for an independent recheck
// with gadget_lattices.py --design). Stop: time budget.
// Limitation: targets are restricted to third parties (phi(d) not 0, d). This excludes the projective-plane designs of
// notes 13.11, where a pair may collapse onto one of its own endpoints; those designs do refute H1 (singer_hub.cpp).
// Usage: ./circulant_hub p ZMAX seconds seed
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <random>
#include <chrono>
#include <map>
#include <algorithm>
#include <functional>
using namespace std;
static int p, ZMAX;
static const int NONE = -1;

static double evaluate(const vector<int> &phi, long long &Nempty, long long &best, uint32_t &bestZ) {
  // pair target masks
  vector<vector<uint32_t>> t(p, vector<uint32_t>(p, 0));
  for (int a = 0; a < p; a++) for (int d = 1; d < p; d++) if (phi[d] != NONE) t[a][(a + d) % p] = 1u << ((a + phi[d]) % p);
  size_t full = (size_t)1 << p;
  vector<uint32_t> T(full, 0);
  for (size_t S = 1; S < full; S++) { int x = __builtin_ctzll(S); size_t R = S & (S - 1); uint32_t v = T[R]; for (size_t r = R; r; r &= r - 1) v |= t[x][__builtin_ctzll(r)]; T[S] = v; }
  Nempty = 0; map<uint32_t, long long> cnt;
  for (size_t S = 0; S < full; S++) {
    uint32_t v = T[S];
    if (v & ~(uint32_t)S) continue;                  // invalid: a target outside S
    if (!v) Nempty++;
    if (!(S & 1)) continue;                          // only Z containing 0, so S contains 0
    int pv = __builtin_popcount(v | 1u);
    if (pv > ZMAX) continue;
    // enumerate Z with (v | 1) subset of Z subset of S, |Z| <= ZMAX
    uint32_t base = v | 1u, freeb = (uint32_t)S & ~base;
    // small enumeration: subsets of freeb of size <= ZMAX - pv
    vector<int> fb; for (uint32_t r = freeb; r; r &= r - 1) fb.push_back(__builtin_ctz(r));
    int m = fb.size(), lim = ZMAX - pv;
    // iterate combinations of size 0..lim
    vector<int> idx;
    function<void(int, uint32_t)> rec = [&](int start, uint32_t Z) {
      cnt[Z]++;
      if ((int)__builtin_popcount(Z) - pv >= lim) return;
      for (int i = start; i < m; i++) rec(i + 1, Z | (1u << fb[i]));
    };
    rec(0, base);
  }
  best = 0; bestZ = 0;
  for (auto &kv : cnt) if (kv.second > best) { best = kv.second; bestZ = kv.first; }
  return (double)best / Nempty;
}

int main(int argc, char **argv) {
  p = atoi(argv[1]); ZMAX = atoi(argv[2]); double secs = atof(argv[3]); int seed = atoi(argv[4]);
  mt19937 rng(seed);
  auto t0 = chrono::steady_clock::now();
  auto elapsed = [&]() { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
  double bestR = 0; long long evals = 0;
  while (elapsed() < secs) {
    // random phi on d = 1..(p-1)/2, then phi(p-d) = phi(d) - d
    vector<int> phi(p, NONE);
    auto setd = [&](int d, int v) { phi[d] = v; phi[p - d] = (v == NONE) ? NONE : ((v - d) % p + p) % p; };
    for (int d = 1; d <= (p - 1) / 2; d++) {
      if (rng() % 4 == 0) setd(d, NONE);
      else { int v; do v = rng() % p; while (v == 0 || v == d); setd(d, v); }
    }
    long long Ne, b; uint32_t bZ;
    double cur = evaluate(phi, Ne, b, bZ); evals++;
    for (int it = 0; it < 400 && elapsed() < secs; it++) {
      vector<int> old = phi;
      int d = 1 + rng() % ((p - 1) / 2);
      if (rng() % 5 == 0) setd(d, NONE); else { int v; do v = rng() % p; while (v == 0 || v == d); setd(d, v); }
      double r = evaluate(phi, Ne, b, bZ); evals++;
      if (r >= cur) { cur = r;
        if (r > bestR) { bestR = r;
          printf("[%.0fs, %lld evals] R = %.4f  N(empty) = %lld  best N(Z) = %lld at Z = %x  phi(1..%d) =", elapsed(), evals, r, Ne, b, bZ, (p - 1) / 2);
          for (int dd = 1; dd <= (p - 1) / 2; dd++) printf(" %d", phi[dd]); printf("\n"); fflush(stdout); }
        if (r >= 1.0) { printf("FOUND H1 failure candidate\n"); fflush(stdout); }
      } else phi = old;
    }
  }
  printf("done: %lld evaluations, best R = %.4f\n", evals, bestR);
}

// Translation-invariant hub designs with several atom orbits: search for (TF) violations (notes 13.12).
//
// Hubs a in Z_k. Atoms (o, a), o < r (orbit), a in Z_k. Atom (o, a) lies below the hubs a + beta_o (beta_o a
// non-empty offset set, so atoms may be shared). The atoms u = (o1, a), v = (o2, a + d) fire the hubs
// a + Phi(o1, o2, d) (an offset mask), with Phi(o2, o1, -d) = Phi(o1, o2, d) - d; rules inside one below set are
// removed. Closed sets: (Z, S) with below(Z) subset S and tgt(S) subset Z, so N(Z) = #{S : below(Z) subset S,
// tgt(S) subset Z}. Translation is an automorphism, so the top family A is translation invariant and every hub lies in
// the fraction mean_{Z in A} |Z| / k of its members. Theorem 13.7 is tested exactly through the level sums of hub 0.
// Designs with an extreme hub (hub 0 not in cl(hubs - 0)) are skipped: by Lemma 2.13 they satisfy (TF).
// Objective (curriculum): mean top-member size + (largest N among larger sets) / N_max.
// Success criterion (predefined): sign > 0 (Theorem 13.7 violation), rechecked with gadget_lattices.py. Stop: time.
// Usage: ./circ2_tf k r seconds seed [maxTargets]
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <random>
#include <chrono>
#include <map>
#include <algorithm>
using namespace std;
typedef uint32_t u32;
static int k, r, q, maxT = 1;
static u32 FULL;
static u32 rotl(u32 m, int s) { s = ((s % k) + k) % k; if (!s) return m; return ((m << s) | (m >> (k - s))) & FULL; }

struct D { vector<u32> beta; vector<vector<vector<u32>>> Phi; };   // Phi[o1][o2][d]

static vector<u32> below, T; static vector<vector<u32>> tg; static vector<long long> N;

static bool build(const D &d) {
  below.assign(k, 0); tg.assign(q, vector<u32>(q, 0));
  for (int o = 0; o < r; o++) for (int a = 0; a < k; a++) for (u32 b = d.beta[o]; b; b &= b - 1) below[(a + __builtin_ctz(b)) % k] |= 1u << (o * k + a);
  for (int o1 = 0; o1 < r; o1++) for (int o2 = 0; o2 < r; o2++) for (int dd = 0; dd < k; dd++) {
    if (o1 == o2 && dd == 0) continue;
    if (d.beta[o1] & rotl(d.beta[o2], dd)) continue;          // u, v below a common hub: no rule
    for (int a = 0; a < k; a++) tg[o1 * k + a][o2 * k + (a + dd) % k] = rotl(d.Phi[o1][o2][dd], a);
  }
  for (int x = 0; x < q; x++) for (int y = 0; y < q; y++) if (tg[x][y] != tg[y][x]) return false;   // consistency
  return true;
}

static bool noExtreme() {   // hub 0 in cl(hubs - 0)?
  u32 B = 0; for (int h = 1; h < k; h++) B |= below[h];
  for (int x = 0; x < q; x++) if (B >> x & 1) for (int y = x + 1; y < q; y++) if ((B >> y & 1) && (tg[x][y] & 1)) return true;
  return false;
}

struct Res { double key, frac; int sign; long long Nmax, n; int topsize; };

static Res evaluate() {
  size_t full = (size_t)1 << q; fill(N.begin(), N.end(), 0);
  for (size_t S = 1; S < full; S++) { int x = __builtin_ctz((u32)S); u32 R = (u32)S & ((u32)S - 1); u32 v = T[R]; for (u32 rr = R; rr; rr &= rr - 1) v |= tg[x][__builtin_ctz(rr)]; T[S] = v; }
  for (size_t S = 0; S < full; S++) {
    u32 H = 0; for (int h = 0; h < k; h++) if ((below[h] & (u32)S) == below[h]) H |= 1u << h;
    u32 t = T[S]; if (t & ~H) continue;
    u32 fr = H & ~t, sub = fr;
    while (true) { N[t | sub]++; if (!sub) break; sub = (sub - 1) & fr; }
  }
  long long Nmax = 0, n = 0; for (u32 Z = 0; Z < (1u << k); Z++) { Nmax = max(Nmax, N[Z]); n += N[Z]; }
  double sz = 0; int cnt = 0, smax = 0; map<long long, long long, greater<long long>> lev;
  for (u32 Z = 0; Z < (1u << k); Z++) if (N[Z]) { lev[N[Z]] += (Z & 1) ? 1 : -1; if (N[Z] == Nmax) { sz += __builtin_popcount(Z); cnt++; smax = max(smax, __builtin_popcount(Z)); } }
  long long nxt = 0; for (u32 Z = 0; Z < (1u << k); Z++) if (__builtin_popcount(Z) > smax) nxt = max(nxt, N[Z]);
  int sign = 0; for (auto &kv : lev) if (kv.second) { sign = kv.second > 0 ? 1 : -1; break; }
  return {sz / cnt + (double)nxt / Nmax, sz / cnt / k, sign, Nmax, n, cnt};
}

int main(int argc, char **argv) {
  k = atoi(argv[1]); r = atoi(argv[2]); double secs = atof(argv[3]); int seed = atoi(argv[4]); if (argc > 5) maxT = atoi(argv[5]);
  q = r * k; FULL = (1u << k) - 1;
  T.assign((size_t)1 << q, 0); N.assign(1u << k, 0);
  mt19937 rng(seed);
  auto t0 = chrono::steady_clock::now();
  auto elapsed = [&]() { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
  auto randMask = [&]() { u32 m = 0; int nt = (rng() % 6 == 0) ? 0 : 1 + rng() % maxT; for (int i = 0; i < nt; i++) m |= 1u << (rng() % k); return m; };
  auto setPhi = [&](D &d, int o1, int o2, int dd, u32 m) {
    d.Phi[o1][o2][dd] = m; d.Phi[o2][o1][(k - dd) % k] = rotl(m, -dd);
    if (o1 == o2 && 2 * dd == k) { u32 mm = m | rotl(m, -dd); d.Phi[o1][o2][dd] = mm; }
  };
  auto randD = [&]() {
    D d; d.beta.assign(r, 0); d.Phi.assign(r, vector<vector<u32>>(r, vector<u32>(k, 0)));
    for (int o = 0; o < r; o++) { d.beta[o] = 1u << (rng() % k); if (rng() % 3 == 0) d.beta[o] |= 1u << (rng() % k); }
    d.beta[0] = 1;   // orbit 0: private atoms
    for (int o1 = 0; o1 < r; o1++) for (int o2 = o1; o2 < r; o2++) for (int dd = (o1 == o2 ? 1 : 0); dd < k; dd++) {
      if (o1 == o2 && 2 * dd > k) continue;
      setPhi(d, o1, o2, dd, randMask());
    }
    return d;
  };
  double best = -1; long long evals = 0;
  while (elapsed() < secs) {
    D d = randD(); if (!build(d)) continue;
    Res cur = evaluate(); evals++; double ck = noExtreme() ? cur.key : -1;
    for (int it = 0; it < 400 && elapsed() < secs; it++) {
      D e = d;
      int kind = rng() % 12;
      if (kind < 11) {
        int o1 = rng() % r, o2 = rng() % r, dd = rng() % k; if (o1 == o2 && dd == 0) dd = 1;
        u32 m = (rng() % 2) ? (e.Phi[o1][o2][dd] ^ (1u << (rng() % k))) : randMask();
        if (__builtin_popcount(m) > maxT) m = 1u << (rng() % k);
        setPhi(e, o1, o2, dd, m);
      } else if (r > 1) { int o = 1 + rng() % (r - 1); u32 m = e.beta[o] ^ (1u << (rng() % k)); if (m) e.beta[o] = m; }
      if (!build(e)) continue;
      Res s = evaluate(); evals++;
      double key = noExtreme() ? s.key : -1;
      if (s.sign > 0 && key >= 0) {
        printf("FOUND Theorem 13.7 violation: frac %.4f Nmax %lld |A| %d n %lld beta:", s.frac, s.Nmax, s.topsize, s.n);
        for (int o = 0; o < r; o++) printf(" %x", e.beta[o]); printf(" Phi:");
        for (int o1 = 0; o1 < r; o1++) for (int o2 = 0; o2 < r; o2++) for (int dd = 0; dd < k; dd++) printf(" %x", e.Phi[o1][o2][dd]);
        printf("\n"); fflush(stdout);
      }
      if (key >= ck) { d = e; cur = s; ck = key;
        if (key > best) { best = key;
          printf("[%.0fs, %lld evals] key %.4f  top-family fraction %.4f  sign %d  Nmax %lld |A| %d n %lld  beta:", elapsed(), evals, key, s.frac, s.sign, s.Nmax, s.topsize, s.n);
          for (int o = 0; o < r; o++) printf(" %x", e.beta[o]); printf("\n"); fflush(stdout); }
      }
    }
  }
  printf("done: %lld evaluations, best key %.4f\n", evals, best);
}

// Search for (TF) violations inside the window of the core C (notes 13.14-13.16): hub-transitive designs with
// q >= 17 atoms. Thm 13.29 proves (TF) for q <= 16, so every earlier search of transitive designs (k <= 16, q = k, or
// q <= 11) was outside the window. Here k is small (k = 7, 9, ...) and the atoms come in r orbits, q = r k up to 64.
//
// Group Z_k acting on hubs a and atoms (o, a), o < r. Atom (o, a) lies below the hubs a + beta_o (beta_o a non-empty
// offset mask; |beta_o| = 1, offset 0, is a private atom). The atoms (o1, a), (o2, a + d) fire the hubs
// a + Phi(o1, o2, d), with Phi(o2, o1, -d) = Phi(o1, o2, d) - d; no rule between atoms below a common hub.
// Fibres without enumerating 2^q atom sets: N(Z) = [tgt(B(Z)) subset Z] * #independent sets of the conflict graph on
// the free atoms of Z (atoms y outside B(Z) with tgt(y, B(Z)) subset Z; y ~ y' iff tgt(y, y') not subset Z).
// Exact (TF) test: transitive, so (TF) fails iff the first non-zero level sum Lambda(v) = sum_{N(Z)=v} (2|Z| - k) is
// positive (Lemma 13.26). Designs with an extreme hub are skipped (Prop. 13.22).
// Objective (hill-climb): key = max over hub sets Z with 2|Z| > k of log2 N(Z) - log2 N_max  (0 = a big set ties the top),
// plus 0.01 * (mean top size / k).
// Success criterion (predefined): Lambda first non-zero > 0; then recheck with an independent program. Stop: time.
// Usage: ./window_tf k r seconds seed [maxTargets [maxShare]]
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <random>
#include <chrono>
#include <map>
#include <unordered_map>
#include <cmath>
#include <algorithm>
#include <string>
using namespace std;
typedef uint64_t u64; typedef uint32_t u32;
static int k, r, q, maxT = 1, maxShare = 1;
static u32 FULL;
static u32 rot(u32 m, int s) { s = ((s % k) + k) % k; if (!s) return m; return ((m << s) | (m >> (k - s))) & FULL; }

struct D { vector<u32> beta; vector<vector<vector<u32>>> Phi; };
static vector<u32> hubsOf;           // hubsOf[x] = hubs above atom x
static vector<vector<u32>> tg;       // tg[x][y]

static unordered_map<u64, unsigned long long> memo; static vector<u64> ADJ;
static unsigned long long cnt(u64 m) {
  if (!m) return 1;
  auto it = memo.find(m); if (it != memo.end()) return it->second;
  int best = -1, bd = -1;
  for (u64 t = m; t; t &= t - 1) { int v = __builtin_ctzll(t); int d = __builtin_popcountll(ADJ[v] & m); if (d > bd) { bd = d; best = v; } }
  unsigned long long res;
  if (bd == 0) res = 1ULL << __builtin_popcountll(m);
  else res = cnt(m & ~(1ULL << best)) + cnt(m & ~(1ULL << best) & ~ADJ[best]);
  if (memo.size() < 3000000) memo[m] = res;
  return res;
}
static unsigned long long indep(const vector<u64> &adj, u64 verts) { ADJ = adj; memo.clear(); return cnt(verts); }

static bool build(const D &d) {
  hubsOf.assign(q, 0); tg.assign(q, vector<u32>(q, 0));
  for (int o = 0; o < r; o++) for (int a = 0; a < k; a++) hubsOf[o * k + a] = rot(d.beta[o], a);
  for (int o1 = 0; o1 < r; o1++) for (int o2 = 0; o2 < r; o2++) for (int dd = 0; dd < k; dd++) {
    if (o1 == o2 && dd == 0) continue;
    if (d.beta[o1] & rot(d.beta[o2], dd)) continue;
    for (int a = 0; a < k; a++) tg[o1 * k + a][o2 * k + (a + dd) % k] = rot(d.Phi[o1][o2][dd], a);
  }
  for (int x = 0; x < q; x++) for (int y = 0; y < q; y++) if (tg[x][y] != tg[y][x]) return false;
  return true;
}
static bool noExtreme() {   // hub 0 fired by a pair of atoms that both lie below hubs other than 0
  for (int x = 0; x < q; x++) if (hubsOf[x] & ~1u) for (int y = x + 1; y < q; y++) if ((hubsOf[y] & ~1u) && (tg[x][y] & 1)) return true;
  return false;
}
static vector<unsigned long long> N;
static void fibres() {
  N.assign(1u << k, 0);
  for (u32 Z = 0; Z < (1u << k); Z++) {
    u64 B = 0; for (int x = 0; x < q; x++) if (hubsOf[x] & Z) B |= 1ULL << x;
    bool closed = true;
    for (int x = 0; x < q && closed; x++) if (B >> x & 1) for (int y = x + 1; y < q; y++) if ((B >> y & 1) && (tg[x][y] & ~Z)) { closed = false; break; }
    if (!closed) continue;
    u64 F = 0;
    for (int y = 0; y < q; y++) if (!(B >> y & 1)) { bool ok = true; for (int x = 0; x < q && ok; x++) if ((B >> x & 1) && (tg[x][y] & ~Z)) ok = false; if (ok) F |= 1ULL << y; }
    vector<u64> adj(q, 0);
    for (int y = 0; y < q; y++) if (F >> y & 1) for (int z = 0; z < q; z++) if (z != y && (F >> z & 1) && (tg[y][z] & ~Z)) adj[y] |= 1ULL << z;
    N[Z] = indep(adj, F);
  }
}
struct Res { double key; int sign; unsigned long long Nmax; double meanTop; int topCount; };
static Res evaluate() {
  fibres();
  unsigned long long Nmax = 0; for (auto v : N) Nmax = max(Nmax, v);
  map<unsigned long long, long long, greater<unsigned long long>> lev; double sz = 0; int c = 0; double bestBig = -1e9;
  for (u32 Z = 0; Z < (1u << k); Z++) if (N[Z]) {
    int s = __builtin_popcount(Z); lev[N[Z]] += 2 * s - k;
    if (N[Z] == Nmax) { sz += s; c++; }
    if (2 * s > k) bestBig = max(bestBig, log2((double)N[Z]) - log2((double)Nmax));
  }
  int sign = 0; for (auto &kv : lev) if (kv.second) { sign = kv.second > 0 ? 1 : -1; break; }
  return {bestBig + 0.01 * sz / c / k, sign, Nmax, sz / c, c};
}

int main(int argc, char **argv) {
  if (string(argv[1]) == "dump") {   // ./window_tf dump k r seed maxT maxShare : print one random design and its fibres
    k = atoi(argv[2]); r = atoi(argv[3]); int seed = atoi(argv[4]); maxT = atoi(argv[5]); maxShare = atoi(argv[6]);
    q = r * k; FULL = (1u << k) - 1; mt19937 rng(seed);
    auto randMask = [&]() { u32 m = 0; int nt = (rng() % 6 == 0) ? 0 : 1 + rng() % maxT; for (int i = 0; i < nt; i++) m |= 1u << (rng() % k); return m; };
    while (true) {
      D d; d.beta.assign(r, 0); d.Phi.assign(r, vector<vector<u32>>(r, vector<u32>(k, 0)));
      for (int o = 0; o < r; o++) { d.beta[o] = 1u << (rng() % k); int ex = rng() % maxShare; for (int i = 0; i < ex; i++) d.beta[o] |= 1u << (rng() % k); }
      for (int o1 = 0; o1 < r; o1++) for (int o2 = o1; o2 < r; o2++) for (int dd = (o1 == o2 ? 1 : 0); dd < k; dd++) {
        if (o1 == o2 && 2 * dd > k) continue;
        u32 m = randMask(); if (o1 == o2 && 2 * dd == k) m |= rot(m, -dd);
        d.Phi[o1][o2][dd] = m; d.Phi[o2][o1][(k - dd) % k] = rot(m, -dd);
      }
      if (!build(d)) continue;
      fibres();
      printf("%d %d\n", k, q);
      for (int x = 0; x < q; x++) printf("%u ", hubsOf[x]); printf("\n");
      for (int x = 0; x < q; x++) { for (int y = 0; y < q; y++) printf("%u ", tg[x][y]); printf("\n"); }
      for (u32 Z = 0; Z < (1u << k); Z++) printf("%llu ", N[Z]); printf("\n");
      return 0;
    }
  }
  k = atoi(argv[1]); r = atoi(argv[2]); double secs = atof(argv[3]); int seed = atoi(argv[4]);
  if (argc > 5) maxT = atoi(argv[5]); if (argc > 6) maxShare = atoi(argv[6]);
  q = r * k; FULL = (1u << k) - 1; if (q > 64) { printf("q <= 64\n"); return 1; }
  mt19937 rng(seed);
  auto t0 = chrono::steady_clock::now();
  auto elapsed = [&]() { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
  auto randMask = [&]() { u32 m = 0; int nt = (rng() % 6 == 0) ? 0 : 1 + rng() % maxT; for (int i = 0; i < nt; i++) m |= 1u << (rng() % k); return m; };
  auto setPhi = [&](D &d, int o1, int o2, int dd, u32 m) {
    if (o1 == o2 && 2 * dd == k) m |= rot(m, -dd);
    d.Phi[o1][o2][dd] = m; d.Phi[o2][o1][(k - dd) % k] = rot(m, -dd);
  };
  auto randBeta = [&]() { u32 m = 1u << (rng() % k); int extra = rng() % maxShare; for (int i = 0; i < extra; i++) m |= 1u << (rng() % k); return m; };
  auto randD = [&]() {
    D d; d.beta.assign(r, 0); d.Phi.assign(r, vector<vector<u32>>(r, vector<u32>(k, 0)));
    for (int o = 0; o < r; o++) d.beta[o] = (o == 0) ? 1u : randBeta();
    for (int o1 = 0; o1 < r; o1++) for (int o2 = o1; o2 < r; o2++) for (int dd = (o1 == o2 ? 1 : 0); dd < k; dd++) {
      if (o1 == o2 && 2 * dd > k) continue;
      setPhi(d, o1, o2, dd, randMask());
    }
    return d;
  };
  double best = -1e18; long long evals = 0, found = 0;
  while (elapsed() < secs) {
    D d = randD(); if (!build(d)) continue;
    double ck = noExtreme() ? evaluate().key : -1e9; evals++;
    for (int it = 0; it < 300 && elapsed() < secs; it++) {
      D e = d; int kind = rng() % 12;
      if (kind < 11) {
        int o1 = rng() % r, o2 = rng() % r, dd = rng() % k; if (o1 == o2 && dd == 0) dd = 1;
        u32 m = (rng() % 2) ? (e.Phi[o1][o2][dd] ^ (1u << (rng() % k))) : randMask();
        if (__builtin_popcount(m) > maxT) m = 1u << (rng() % k);
        setPhi(e, o1, o2, dd, m);
      } else if (r > 1) { int o = 1 + rng() % (r - 1); e.beta[o] = randBeta(); }
      if (!build(e)) continue;
      if (!noExtreme()) continue;
      Res s = evaluate(); evals++;
      if (s.sign > 0) {
        found++; printf("FOUND (TF) violation: Nmax %llu |A| %d mean top size %.3f  beta:", s.Nmax, s.topCount, s.meanTop);
        for (int o = 0; o < r; o++) printf(" %x", e.beta[o]); printf("  Phi:");
        for (int o1 = 0; o1 < r; o1++) for (int o2 = 0; o2 < r; o2++) for (int dd = 0; dd < k; dd++) printf(" %x", e.Phi[o1][o2][dd]);
        printf("\n"); fflush(stdout);
      }
      if (s.key >= ck) { d = e; ck = s.key;
        if (s.key > best) { best = s.key; printf("[%.0fs, %lld evals] key %.4f  Nmax %llu  N(empty) %llu  |A| %d  mean top size %.3f  sign %d  beta:", elapsed(), evals, s.key, s.Nmax, N[0], s.topCount, s.meanTop, s.sign);
          for (int o = 0; o < r; o++) printf(" %x", e.beta[o]); printf("\n"); fflush(stdout); }
      }
    }
  }
  printf("done: %lld evaluations, best key %.4f, violations %lld\n", evals, best, found);
}

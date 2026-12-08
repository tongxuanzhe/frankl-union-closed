// Direct search for (TF) violations in the hub model (notes 13.12).
//
// Hub model: hubs 0..p-1, atoms 0..q-1; hub h lies above the atoms below[h] (non-empty; atoms may be shared); the
// join of atoms x, y lies above every hub in tgt[x][y] (never inside one below[h]). Closed sets are the pairs
// (Z, S) with below(Z) subset S and tgt(S) subset Z, so N(Z) = #{S : below(Z) subset S, tgt(S) subset Z}.
// The lattice has M = hubs, J0 = atoms, k = p.
// Theorem 13.7 test, exactly, for P = N: let v1 > v2 > ... be the distinct fibre sizes and
// s_h(v) = sum_{N(Z) = v} sigma_h(Z); (TF) is violated iff for every hub h the first non-zero s_h(v) is positive.
// Frankl (hence (TF)) is proved for k <= 6 (Theorem 2.14), so p >= 7 is the interesting range.
// Search: hill-climb on (below, tgt); score = max over t in {1,2,...,64} of F_t, the Frankl ratio of the fibre power
// L^{x t} (min_h sum_{Z containing h} N(Z)^t / sum_Z N(Z)^t); as t grows it tends to the top-family frequency.
// F_t > 1/2 would be a Frankl counterexample outright.
// Success criterion (predefined): an exact Theorem 13.7 violation, rechecked with gadget_lattices.py --design.
// Stop: time budget.
// Mode big: key = min frequency + 0.1 mean frequency + 0.01 (next fibre ratio), aimed at large top members.
// Usage: ./tf_hub p q seconds seed [private] [big]   (private: hub h above atom h only, q >= p, extra atoms shared/random)
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <random>
#include <chrono>
#include <map>
#include <algorithm>
#include <string>
#include <cmath>
using namespace std;
typedef uint32_t u32;
static int p, q;

struct Design { vector<u32> below; vector<vector<u32>> tgt; };

static bool valid(const Design &d) {
  u32 cov = 0;
  for (int h = 0; h < p; h++) {
    if (!d.below[h]) return false; cov |= d.below[h];
    for (u32 r = d.below[h]; r; r &= r - 1) { int x = __builtin_ctz(r); for (u32 s = r & (r - 1); s; s &= s - 1) if (d.tgt[x][__builtin_ctz(s)]) return false; }
  }
  return cov == ((1u << q) - 1);
}

// Lemma 2.13 with C = {h}: if h is not in cl(hubs - h), hub h satisfies Frankl in every fibre power, and (TF) cannot
// fail. Here cl(hubs - h) contains h iff some pair of atoms, both below hubs other than h, fires h.
static bool noExtreme(const Design &d) {
  for (int h = 0; h < p; h++) {
    u32 B = 0; for (int g = 0; g < p; g++) if (g != h) B |= d.below[g];
    bool hit = false;
    for (u32 r = B; r && !hit; r &= r - 1) { int x = __builtin_ctz(r); for (u32 s = r & (r - 1); s; s &= s - 1) if (d.tgt[x][__builtin_ctz(s)] >> h & 1) { hit = true; break; } }
    if (!hit) return false;
  }
  return true;
}

static vector<long long> fibres(const Design &d) {
  vector<long long> N(1u << p, 0);
  vector<u32> T(1u << q, 0);
  for (u32 S = 1; S < (1u << q); S++) { int x = __builtin_ctz(S); u32 R = S & (S - 1); u32 v = T[R]; for (u32 r = R; r; r &= r - 1) v |= d.tgt[x][__builtin_ctz(r)]; T[S] = v; }
  for (u32 S = 0; S < (1u << q); S++) {
    u32 H = 0; for (int h = 0; h < p; h++) if ((d.below[h] & S) == d.below[h]) H |= 1u << h;
    u32 t = T[S]; if (t & ~H) continue;
    u32 fr = H & ~t, sub = fr;
    while (true) { N[t | sub]++; if (!sub) break; sub = (sub - 1) & fr; }
  }
  return N;
}

struct Score { double minfreq, mean; bool violated; long long Nmax; int topsize; long long n; double Ft; int tbest; double big; };
static bool BIG = false;

// F_t = min_h sum_{Z containing h} N(Z)^t / sum_Z N(Z)^t, the Frankl ratio min_h |up m_h| / n of the fibre power L^{x t}.
static double Fratio(const vector<long long> &N, double t, long long Nmax) {
  double tot = 0; vector<double> up(p, 0);
  for (u32 Z = 0; Z < N.size(); Z++) if (N[Z] > 0) { double v = pow((double)N[Z] / Nmax, t); tot += v; for (int h = 0; h < p; h++) if (Z >> h & 1) up[h] += v; }
  double mn = 1; for (int h = 0; h < p; h++) mn = min(mn, up[h] / tot); return mn;
}

static Score score(const vector<long long> &N) {
  // only closed Z have N > 0
  long long Nmax = 0, n = 0; for (long long v : N) { Nmax = max(Nmax, v); n += v; }
  vector<u32> A; for (u32 Z = 0; Z < N.size(); Z++) if (N[Z] == Nmax) A.push_back(Z);
  double mn = 1, mean = 0; for (u32 Z : A) mean += __builtin_popcount(Z);
  for (int h = 0; h < p; h++) { int c = 0; for (u32 Z : A) c += Z >> h & 1; mn = min(mn, (double)c / A.size()); }
  // exact Theorem 13.7 test
  map<long long, vector<u32>, greater<long long>> lev; for (u32 Z = 0; Z < N.size(); Z++) if (N[Z] > 0) lev[N[Z]].push_back(Z);
  bool viol = true;
  for (int h = 0; h < p && viol; h++) {
    int sign = 0;
    for (auto &kv : lev) { long long s = 0; for (u32 Z : kv.second) s += (Z >> h & 1) ? 1 : -1; if (s) { sign = s > 0 ? 1 : -1; break; } }
    if (sign <= 0) viol = false;
  }
  // big-mode key: min frequency + 0.1 mean frequency + 0.01 (largest N among sets larger than every top member) / N_max
  int smax = 0; for (u32 Z : A) smax = max(smax, __builtin_popcount(Z));
  long long nxt = 0; for (u32 Z = 0; Z < N.size(); Z++) if (__builtin_popcount(Z) > smax) nxt = max(nxt, N[Z]);
  double big = mn + 0.1 * mean / A.size() / p + 0.01 * (double)nxt / Nmax;
  double Ft = 0; int tb = 0; for (int t : {1, 2, 4, 8, 16, 32, 64}) { double f = Fratio(N, t, Nmax); if (f > Ft) { Ft = f; tb = t; } }
  return {mn, mean / A.size() / p, viol, Nmax, (int)A.size(), n, Ft, tb, big};
}

int main(int argc, char **argv) {
  p = atoi(argv[1]); q = atoi(argv[2]); double secs = atof(argv[3]); int seed = atoi(argv[4]);
  bool priv = false; for (int i = 5; i < argc; i++) { if (string(argv[i]) == "private") priv = true; if (string(argv[i]) == "big") BIG = true; }
  mt19937 rng(seed);
  auto t0 = chrono::steady_clock::now();
  auto elapsed = [&]() { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
  auto randDesign = [&]() {
    Design d; d.below.assign(p, 0); d.tgt.assign(q, vector<u32>(q, 0));
    do {
      fill(d.below.begin(), d.below.end(), 0);
      if (priv) { for (int h = 0; h < p; h++) d.below[h] = 1u << h; for (int x = p; x < q; x++) d.below[rng() % p] |= 1u << x; }
      else for (int x = 0; x < q; x++) { d.below[rng() % p] |= 1u << x; if (rng() % 4 == 0) d.below[rng() % p] |= 1u << x; }
    } while (find(d.below.begin(), d.below.end(), 0u) != d.below.end());
    for (int x = 0; x < q; x++) for (int y = x + 1; y < q; y++) if (rng() % 10 < 7) { u32 m = 1u << (rng() % p); if (rng() % 5 == 0) m |= 1u << (rng() % p); d.tgt[x][y] = d.tgt[y][x] = m; }
    // remove rules inside a below set
    for (int h = 0; h < p; h++) for (int x = 0; x < q; x++) for (int y = 0; y < q; y++) if ((d.below[h] >> x & 1) && (d.below[h] >> y & 1)) d.tgt[x][y] = 0;
    return d;
  };
  double best = -1; long long evals = 0, found = 0;
  while (elapsed() < secs) {
    Design d = randDesign(); if (!valid(d)) continue;
    Score cur = score(fibres(d)); evals++;
    for (int it = 0; it < 3000 && elapsed() < secs; it++) {
      Design e = d;
      int kind = rng() % 10;
      if (kind < 7) { int x = rng() % q, y; do y = rng() % q; while (y == x); e.tgt[x][y] ^= 1u << (rng() % p); e.tgt[y][x] = e.tgt[x][y]; }
      else if (kind < 9) { int x = rng() % q, y; do y = rng() % q; while (y == x); e.tgt[x][y] = e.tgt[y][x] = 0; }
      else if (!priv) { int x = rng() % q, h = rng() % p; e.below[h] ^= 1u << x; }
      else { int x = p + (q > p ? rng() % (q - p) : 0), h = rng() % p; if (x < q) e.below[h] ^= 1u << x; }
      if (!valid(e)) continue;
      Score s = score(fibres(e)); evals++;
      double key = noExtreme(e) ? (BIG ? s.big : s.Ft) : -1, ck = noExtreme(d) ? (BIG ? cur.big : cur.Ft) : -1;
      if (s.violated) {
        found++;
        printf("FOUND (TF) violation: Nmax %lld |A| %d n %lld minfreq %.4f\n  design (%d, %d, [", s.Nmax, s.topsize, s.n, s.minfreq, p, q);
        for (int h = 0; h < p; h++) printf("%u%s", e.below[h], h + 1 < p ? ", " : "], [");
        for (int x = 0; x < q; x++) { printf("["); for (int y = 0; y < q; y++) printf("%u%s", e.tgt[x][y], y + 1 < q ? ", " : "]"); printf("%s", x + 1 < q ? ", " : "])\n"); }
        fflush(stdout); if (found > 5) return 0;
      }
      if (key >= ck) { d = e; cur = s;
        if (key > best) { best = key; printf("[%.0fs, %lld evals] key %.4f  max_t F_t %.4f (t=%d)  top-family minfreq %.4f mean |Z|/p %.4f  Nmax %lld |A| %d n %lld\n", elapsed(), evals, key, s.Ft, s.tbest, s.minfreq, s.mean, s.Nmax, s.topsize, s.n);
          if (s.Ft > 0.5) printf("FOUND Frankl counterexample candidate: fibre power t=%d\n", s.tbest); fflush(stdout); }
      }
    }
  }
  printf("done: %lld evaluations, best %.4f, violations %lld\n", evals, best, found);
}

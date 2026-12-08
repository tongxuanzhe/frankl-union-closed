// Test of the inequality (Q1) of notes 13.17 in Z_k-invariant hub designs with r atom orbits (the model of
// window_tf.cpp, but brute force over all atom sets, so q = r k <= 20).
//   (Q1)  N(Z) <= I(Z) := #{X subset of the atoms outside B(Z) : no pair of X carries a rule}
// for every hub set Z. Here N(Z) = #{S : B(Z) subset S, tgt(S) subset Z}, B(Z) = atoms below some hub of Z, tgt(S) =
// union of the target sets of the pairs inside S. (Q1) for all Z != empty gives N(Z) < N(empty), so the empty set
// is the unique top member and (TF) holds (Lemma 13.26).
// Random designs: atom (o, a) lies below the hubs a + beta_o; the pair (o1, a), (o2, a + d) fires a + Phi(o1, o2, d)
// (a hub mask, possibly empty = no rule), Phi(o2, o1, -d) = Phi(o1, o2, d) - d; no rule between atoms below a common
// hub. k odd. Reports violations of (Q1) and of N(Z) <= N(empty). Usage: ./q1_multi k r designs seed [pNone [maxTgt]]
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <random>
using namespace std;
typedef uint32_t u32;
int k, r, q; u32 FULLH;
u32 rot(u32 m, int s) { s = ((s % k) + k) % k; if (!s) return m; return ((m << s) | (m >> (k - s))) & FULLH; }
int main(int argc, char **argv) {
  k = atoi(argv[1]); r = atoi(argv[2]); int designs = atoi(argv[3]); mt19937 rng(atoi(argv[4]));
  double pNone = argc > 5 ? atof(argv[5]) : 0.3; int maxTgt = argc > 6 ? atoi(argv[6]) : 1;
  q = r * k; FULLH = (1u << k) - 1; u32 FULLA = (q == 32) ? ~0u : ((1u << q) - 1);
  long long q1fail = 0, topfail = 0, tested = 0; double worstQ1 = 0;
  vector<u32> tgtS(1u << q);
  for (int it = 0; it < designs; it++) {
    vector<u32> beta(r);
    for (int o = 0; o < r; o++) { beta[o] = 0; while (!beta[o]) beta[o] = (rng() & FULLH) & (rng() & FULLH) & (rng() & FULLH); }
    if (it % 3 == 0) beta[0] = 1;   // keep private atoms common
    // Phi[o1][o2][d]
    vector<vector<vector<u32>>> Phi(r, vector<vector<u32>>(r, vector<u32>(k, 0)));
    auto rnd = [&]() -> u32 { if ((rng() % 1000) < pNone * 1000) return 0; u32 m = 0; int c = 1 + rng() % maxTgt; while (__builtin_popcount(m) < c) m |= 1u << (rng() % k); return m; };
    for (int o1 = 0; o1 < r; o1++) for (int o2 = o1; o2 < r; o2++) for (int d = 0; d < k; d++) {
      if (o1 == o2 && (d == 0 || 2 * d > k)) continue;
      if (beta[o1] & rot(beta[o2], d)) continue;
      u32 m = rnd(); Phi[o1][o2][d] = m; Phi[o2][o1][(k - d) % k] = rot(m, -d);
    }
    // pair targets between atoms x = (o1, a), y = (o2, b)
    vector<vector<u32>> tg(q, vector<u32>(q, 0)); vector<u32> hubsOf(q);
    for (int o = 0; o < r; o++) for (int a = 0; a < k; a++) hubsOf[o * k + a] = rot(beta[o], a);
    for (int o1 = 0; o1 < r; o1++) for (int o2 = 0; o2 < r; o2++) for (int d = 0; d < k; d++) {
      if (o1 == o2 && d == 0) continue;
      if (beta[o1] & rot(beta[o2], d)) continue;
      for (int a = 0; a < k; a++) tg[o1 * k + a][o2 * k + (a + d) % k] = rot(Phi[o1][o2][d], a);
    }
    bool sym = true; for (int x = 0; x < q; x++) for (int y = 0; y < q; y++) if (tg[x][y] != tg[y][x]) sym = false;
    if (!sym) { printf("asymmetric design (bug)\n"); return 1; }
    // tgt(S) for all S, incrementally: tgt(S) = tgt(S - x) | union_{y in S - x} tg[x][y]
    tgtS[0] = 0;
    for (u32 S = 1; S <= FULLA; S++) { int x = 31 - __builtin_clz(S); u32 R = S & ~(1u << x); u32 t = tgtS[R]; for (u32 m = R; m; m &= m - 1) t |= tg[x][__builtin_ctz(m)]; tgtS[S] = t; if (S == FULLA) break; }
    auto below = [&](u32 Z) { u32 B = 0; for (int x = 0; x < q; x++) if (hubsOf[x] & Z) B |= 1u << x; return B; };
    double Ne = 0; for (u32 S = 0;; S++) { if (!tgtS[S]) Ne++; if (S == FULLA) break; }
    for (u32 Z = 1; Z <= FULLH; Z++) {
      u32 B = below(Z), Wc = FULLA & ~B; double N = 0, I = 0;
      for (u32 X = Wc;; X = (X - 1) & Wc) { if ((tgtS[X | B] & ~Z) == 0) N++; if (!tgtS[X]) I++; if (!X) break; }
      tested++;
      if (N > I) { q1fail++; if (N - I > worstQ1) { worstQ1 = N - I; printf("Q1 FAIL design %d Z %x N %.0f I %.0f N(empty) %.0f beta:", it, Z, N, I, Ne); for (u32 b : beta) printf(" %x", b); printf("\n"); } }
      if (N > Ne) { topfail++; printf("TOP FAIL design %d Z %x N(Z) %.0f > N(empty) %.0f\n", it, Z, N, Ne); }
    }
  }
  printf("k %d r %d: %d designs, %lld (design, Z) tests: Q1 failures %lld, N(Z) > N(empty) failures %lld\n", k, r, designs, tested, q1fail, topfail);
}

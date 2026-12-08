// Exhaustive test of the quantitative lemma (notes 13.17) in the cyclic private-atom class.
// Z_k acts on k hubs, hub i has the private atom i, rules are translation invariant: the pair {a, a+d} has the target
// set a + R(d) (R(k-d) = R(d) - d). T is a hub set all of whose translates are closed, so every target set lies in
// K_T(d) = intersection of the translates of T containing 0 and d (Lemma 13.24). For d != k/2 a single target is
// enough (a larger target set leaves N(empty) unchanged and can only shrink N(T)); for d = k/2 the target set must be
// invariant under +k/2, so the minimal choices are {e, e + k/2}.
// For EVERY T with |T| >= LO (default ceil(k/2)) up to rotation and units and EVERY such design, compute by brute
// force over subsets
//     N(T)     = #{S : T subset S, every pair of S has its targets in T}
//     N(empty) = #{S : no pair of S carries a rule}
// and report max N(T) / N(empty), the minimum of 2 (N(empty) - 1) - k N(T)   (candidate inequality (P)),
// the maximum of N(T) - i(G[W]) (inequality (Q); i(G[W]) = rule-free subsets of the complement W, brute force),
// and the free-set statistics (|F|, designs with N(T) > |F| + 1).
// Independent of tsweep.cpp: no recursion, no memo, no free-set reduction. Usage: ./pexact k
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <set>
#include <algorithm>
using namespace std;
typedef uint32_t u32;
int k; u32 FULL;
u32 rot(u32 m, int s) { s = ((s % k) + k) % k; if (!s) return m; return ((m << s) | (m >> (k - s))) & FULL; }
int gcd_(int a, int b) { return b ? gcd_(b, a % b) : a; }
int main(int argc, char **argv) {
  k = atoi(argv[1]); FULL = (1u << k) - 1;
  int lo = (k + 1) / 2; if (getenv("LO")) lo = atoi(getenv("LO"));
  vector<int> units; for (int u = 1; u < k; u++) if (gcd_(u, k) == 1) units.push_back(u);
  auto mul = [&](u32 m, int u) { u32 r = 0; for (int i = 0; i < k; i++) if (m >> i & 1) r |= 1u << (i * u % k); return r; };
  auto canon = [&](u32 m) { u32 b = ~0u; for (int u : units) { u32 a = mul(m, u); for (int s = 0; s < k; s++) b = min(b, rot(a, s)); } return b; };
  int H = k / 2;   // differences 1..H; d = H is self-paired when k is even
  // N(empty) depends only on the set of differences carrying a rule: brute force over all subsets of Z_k
  vector<double> Nempty(1u << H, 0);
  for (u32 Dm = 0; Dm < (1u << H); Dm++) {
    u32 Dset = 0; for (int d = 1; d <= H; d++) if (Dm >> (d - 1) & 1) Dset |= (1u << d) | (1u << (k - d));
    double c = 0;
    for (u32 S = 0; S <= FULL; S++) { bool ok = true; for (int a = 0; a < k && ok; a++) if (S >> a & 1) if (rot(S, -a) & Dset) ok = false; if (ok) c++; }
    Nempty[Dm] = c;
  }
  set<u32> seen; vector<u32> reps;
  for (u32 m = 1; m <= FULL; m += 2) { if (__builtin_popcount(m) < lo || m == FULL) continue; u32 c = canon(m); if (seen.insert(c).second) reps.push_back(c); }
  double bestRatio = 0, minSlack = 1e18; u32 rT = 0, sT = 0; double rNT = 0, rNe = 0, sNT = 0, sNe = 0; long long designs = 0;
  vector<int> rR, sR; long long nonClique = 0; double maxExtra = 0, exNT = 0; int exF = 0, maxF = 0; u32 exT = 0, mfT = 0; double maxQ1 = -1e18, q1NT = 0, q1GW = 0; u32 q1T = 0;
  for (u32 T : reps) {
    vector<u32> K(k, FULL);
    for (int j = 0; j < k; j++) { u32 t = rot(T, j); if (!(t & 1)) continue; for (int d = 1; d < k; d++) if (t >> d & 1) K[d] &= t; }
    vector<vector<u32>> opts(H + 1);   // opts[d]: target sets relative to a (0 = no rule)
    for (int d = 1; d <= H; d++) {
      opts[d].push_back(0);
      if (2 * d < k) { for (int e = 0; e < k; e++) if (K[d] >> e & 1) opts[d].push_back(1u << e); }
      else { for (int e = 0; e < H; e++) if (K[d] >> e & 1) opts[d].push_back((1u << e) | (1u << (e + H))); }
    }
    vector<int> idx(H + 1, 0);
    while (true) {
      designs++;
      vector<u32> R(k, 0); u32 Dm = 0;
      for (int d = 1; d <= H; d++) { u32 r = opts[d][idx[d]]; if (!r) continue; Dm |= 1u << (d - 1); R[d] = r; R[k - d] = rot(r, -d); }
      // N(T): S = T + X, X subset of the complement; every pair with a rule must have its targets inside T
      u32 W = FULL & ~T; double NT = 0;
      for (u32 X = W;; X = (X - 1) & W) {
        u32 S = T | X; bool ok = true;
        for (int a = 0; a < k && ok; a++) if (S >> a & 1) for (int d = 1; d < k && ok; d++) if (R[d] && (S >> ((a + d) % k) & 1)) if (rot(R[d], a) & ~T) ok = false;
        if (ok) NT++;
        if (!X) break;
      }
      // i(G[W]): rule-free subsets of the complement W
      u32 Dset = 0; for (int d = 1; d < k; d++) if (R[d]) Dset |= 1u << d;
      double GW = 0;
      for (u32 X = W;; X = (X - 1) & W) { bool ok = true; for (int a = 0; a < k && ok; a++) if (X >> a & 1) if (rot(X, -a) & Dset) ok = false; if (ok) GW++; if (!X) break; }
      if (NT - GW > maxQ1) { maxQ1 = NT - GW; q1T = T; q1NT = NT; q1GW = GW; }
      { int nF = 0; for (int y = 0; y < k; y++) if (W >> y & 1) { u32 S = T | (1u << y); bool ok = true;
          for (int a = 0; a < k && ok; a++) if (S >> a & 1) for (int d = 1; d < k && ok; d++) if (R[d] && (S >> ((a + d) % k) & 1)) if (rot(R[d], a) & ~T) ok = false;
          if (ok) nF++; }
        if (NT > nF + 1) { nonClique++; if (NT - nF - 1 > maxExtra) { maxExtra = NT - nF - 1; exT = T; exNT = NT; exF = nF; } }
        if (nF > maxF) { maxF = nF; mfT = T; } }
      double Ne = Nempty[Dm];
      double ratio = NT / Ne, slack = 2 * (Ne - 1) - k * NT;
      if (ratio > bestRatio) { bestRatio = ratio; rT = T; rNT = NT; rNe = Ne; rR.assign(idx.begin(), idx.end()); }
      if (slack < minSlack) { minSlack = slack; sT = T; sNT = NT; sNe = Ne; sR.assign(idx.begin(), idx.end()); }
      int d = 1; while (d <= H && ++idx[d] == (int)opts[d].size()) { idx[d] = 0; d++; }
      if (d > H) break;
    }
  }
  printf("k = %d, |T| >= %d: %zu classes of T, %lld designs\n", k, lo, reps.size(), designs);
  printf("max N(T)/N(empty) = %.4f at T = %x (N(T) %.0f, N(empty) %.0f)\n", bestRatio, rT, rNT, rNe);
  printf("(Q1) max N(T) - i(G[W]) = %.0f at T = %x (N(T) %.0f, i(G[W]) %.0f)\n", maxQ1, q1T, q1NT, q1GW);
  printf("free set: max |F| = %d (T = %x); designs with a good free pair (N(T) > |F|+1): %lld, max excess %.0f at T = %x (N(T) %.0f, |F| %d)\n", maxF, mfT, nonClique, maxExtra, exT, exNT, exF);
  printf("min 2(N(empty)-1) - k N(T) = %.0f at T = %x (N(T) %.0f, N(empty) %.0f)\n", minSlack, sT, sNT, sNe);
}

// collapse_charging.cpp -- verifies the hypothesis (c) of the collapse-charging criterion
// (notes, section 10) for the uniform Max-J closure U_{r,k} (closed sets: |S| <= r-1, and [k]), k <= 2r-2.
// Weight w(S) = 2|S| - k.  A "pattern" is a nonempty family P of positive-weight closed sets with
// C u C' != [k] for all C, C' in P (the sets served by one residual b).  For each pattern it computes an
// upper bound for
//   value(P) = sum_{C in P} w(C) - k - cost(P),
// where cost(P) >= sum over Z in K(P) (intersection closure of P) of c'_P(Z), plus a lower bound for the
// members forced by the confinement lemma (phi_b(S) lies in [S, U_P(S)] for every closed S): a minimum
// cover of the points (exact DP) and a packing bound over requirements |S| <= PACKMAX; the larger is used.
//   c'_P(Z) = #{C in P : Z proper subset of C} * (k - 2|Z|) / N_{|Z|}  for nonempty Z with w(Z) < 0,
//   N_t = number of positive closed sets containing a fixed t-set.
// Integer arithmetic (common denominator D).  Branch and bound over cliques of the compatibility graph;
// pruning uses only that the true cost is monotone in P, so the printed maximum is an upper bound for
// value(P) over ALL patterns.  Also prints the skeleton weight W0 = sum over closed S of w(S).
// Build: g++ -O2 -std=c++17 collapse_charging.cpp -o collapse_charging
// Usage: ./collapse_charging r k [CONFINE=1] [PACKMAX=3]
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <algorithm>
#include <numeric>
typedef unsigned __int128 u128;
int r, k, CONFINE = 1, PACKMAX = 3; std::vector<uint32_t> Pos; std::vector<int> wP; long long D; long long costT[32]; long long bestV; long long nodes = 0; std::vector<uint32_t> bestPat;
std::vector<std::vector<uint64_t>> compat; int NP, NW;
static long long binom(int n, int m) { if (m < 0 || m > n) return 0; long long b = 1; for (int i = 1; i <= m; i++) b = b * (n - m + i) / i; return b; }
static long long value(const std::vector<int>& P) {
  std::vector<uint32_t> K; std::vector<uint32_t> seen;
  auto has = [&](uint32_t x) { return std::find(K.begin(), K.end(), x) != K.end(); };
  for (int i : P) if (!has(Pos[i])) K.push_back(Pos[i]);
  for (size_t a = 0; a < K.size(); a++) for (int i : P) { uint32_t x = K[a] & Pos[i]; if (!has(x)) K.push_back(x); }
  long long v = -k * D;
  auto cprime = [&](uint32_t s) { long long c = 0; if (!s) return c; int t = __builtin_popcount(s); if (2 * t - k >= 0) return c;
    for (int i : P) if ((s & Pos[i]) == s && s != Pos[i]) c += costT[t]; return c; };
  for (int i : P) v += (long long)wP[i] * D;
  for (uint32_t s : K) v -= cprime(s);
  if (!CONFINE) return v;
  uint32_t FULLm = (1u << k) - 1; (void)FULLm;
  // confinement: for each point i, phi_b({i}) is a closed Z with i in Z subset of U_i, where
  // U_i = (meet of C in P containing i) cap (meet over C in P of cl({i} u C^c)).  Lower-bound the extra
  // cost by a minimum-cost cover of the points by such Z (Z already in K cost nothing extra).
  uint32_t FULL = (1u << k) - 1;
  auto clU = [&](uint32_t S) { return (__builtin_popcount(S) <= r - 1) ? S : FULL; };
  std::vector<std::pair<uint32_t, long long>> opts;
  uint32_t need = 0;
  for (int i = 0; i < k; i++) {
    uint32_t U = FULL;
    for (int c : P) { if (Pos[c] >> i & 1) U &= Pos[c]; U &= clU((1u << i) | (FULL & ~Pos[c])); }
    // options: closed Z, i in Z subset U; enumerate submasks of U containing i
    uint32_t rest = U & ~(1u << i);
    bool free_ = false;
    for (uint32_t sub = rest;; sub = (sub - 1) & rest) {
      uint32_t Z = sub | (1u << i);
      if (clU(Z) == Z) { long long c = has(Z) ? 0 : cprime(Z); if (c == 0) free_ = true; else opts.push_back({Z, c}); }
      if (!sub) break;
    }
    if (!free_) need |= 1u << i;
  }
  long long lbDP = 0;
  if (need) {
  std::vector<long long> dp(1u << k, (1LL << 60)); dp[0] = 0;
  for (uint32_t m = 0; m <= FULL; m++) { if (dp[m] >= (1LL << 60) || (m & need) != m) continue;
    for (auto& o : opts) { uint32_t m2 = (m | o.first) & need; if (m2 != m && dp[m] + o.second < dp[m2]) dp[m2] = dp[m] + o.second; } }
  lbDP = dp[need]; }
  // packing bound over requirements S (closed, 1 <= |S| <= PACKMAX): phi_b(S) in [S, U(S)]
  long long lbPack = 0;
  if (PACKMAX > 0) {
    struct Req { long long m; std::vector<uint32_t> O; };
    std::vector<Req> reqs;
    for (uint32_t S = 1; S <= FULL; S++) {
      int sz = __builtin_popcount(S); if (sz > PACKMAX || clU(S) != S) continue;
      uint32_t U = FULL;
      for (int c : P) { if ((S & Pos[c]) == S) U &= Pos[c]; U &= clU(S | (FULL & ~Pos[c])); }
      uint32_t rest = U & ~S; bool fr = false; Req q; q.m = (1LL << 60);
      for (uint32_t sub = rest;; sub = (sub - 1) & rest) {
        uint32_t Z = sub | S;
        if (clU(Z) == Z) { long long c = has(Z) ? 0 : cprime(Z); if (c == 0) { fr = true; break; } q.O.push_back(Z); q.m = std::min(q.m, c); }
        if (!sub) break;
      }
      if (!fr && !q.O.empty()) reqs.push_back(q);
    }
    std::sort(reqs.begin(), reqs.end(), [](const Req& a, const Req& b) { return a.m > b.m; });
    std::vector<uint32_t> used;
    for (auto& q : reqs) {
      bool clash = false; for (uint32_t Z : q.O) if (std::find(used.begin(), used.end(), Z) != used.end()) { clash = true; break; }
      if (!clash) { lbPack += q.m; for (uint32_t Z : q.O) used.push_back(Z); }
    }
  }
  return v - std::max(lbDP, lbPack);

}
static void rec(std::vector<int>& P, std::vector<uint64_t> cand, long long gainLeftDummy) {
  nodes++;
  long long v = value(P); if (v > bestV) { bestV = v; bestPat.clear(); for (int i : P) bestPat.push_back(Pos[i]); }
  // bound: adding any further sets adds at most their weights, costs are monotone
  long long ub = v; for (int w = 0; w < NW; w++) for (uint64_t c = cand[w]; c; c &= c - 1) ub += (long long)wP[w * 64 + __builtin_ctzll(c)] * D;
  if (ub <= bestV) return;
  for (int w = 0; w < NW; w++) {
    while (cand[w]) {
      int j = w * 64 + __builtin_ctzll(cand[w]); cand[w] &= cand[w] - 1;
      std::vector<uint64_t> nc(NW); for (int x = 0; x < NW; x++) nc[x] = cand[x] & compat[j][x];
      P.push_back(j); rec(P, nc, 0); P.pop_back();
    }
  }
}
int main(int argc, char** argv) {
  r = atoi(argv[1]); k = atoi(argv[2]); if (argc > 3) CONFINE = atoi(argv[3]); if (argc > 4) PACKMAX = atoi(argv[4]);
  for (uint32_t S = 0; S < (1u << k); S++) { int s = __builtin_popcount(S); if (s <= r - 1 && 2 * s > k) { Pos.push_back(S); wP.push_back(2 * s - k); } }
  NP = Pos.size(); NW = (NP + 63) / 64;
  // N_t
  long long N[32]; D = 1;
  for (int t = 1; t < k; t++) { N[t] = 0; for (int s = 0; s <= r - 1; s++) if (2 * s > k && s > t) N[t] += binom(k - t, s - t); if (N[t]) D = std::lcm(D, N[t]); }
  for (int t = 1; t < k; t++) costT[t] = (2 * t - k < 0 && N[t]) ? (long long)(k - 2 * t) * (D / N[t]) : 0;
  compat.assign(NP, std::vector<uint64_t>(NW, 0));
  uint32_t FULL = (1u << k) - 1;
  for (int i = 0; i < NP; i++) for (int j = 0; j < NP; j++) if ((Pos[i] | Pos[j]) != FULL) compat[i][j / 64] |= 1ULL << (j % 64);
  // W0 = skeleton weight
  long long W0 = k; for (int s = 0; s <= r - 1; s++) W0 += binom(k, s) * (2 * s - k);
  printf("U_{%d,%d}: positive closed sets %d, skeleton weight W0 = %lld, denominator D = %lld\n", r, k, NP, W0, D);
  bestV = -(1LL << 62);
  // symmetry: for each size s, fix C0 = {0..s-1}; enumerate families containing C0 whose other members have size <= s
  //           (every family has a largest member; map it to C0)
  for (int i0 = 0; i0 < NP; i0++) {
    int s0 = __builtin_popcount(Pos[i0]); if (Pos[i0] != (1u << s0) - 1) continue;
    std::vector<uint64_t> cand(NW, 0);
    for (int j = 0; j < NP; j++) if (j != i0 && __builtin_popcount(Pos[j]) <= s0 && (compat[i0][j / 64] >> (j % 64) & 1)) {
      // avoid double counting not needed for a maximum
      cand[j / 64] |= 1ULL << (j % 64);
    }
    std::vector<int> P{ i0 }; rec(P, cand, 0);
  }
  printf("best pattern:"); for (uint32_t c : bestPat) { printf(" {"); for (int i = 0; i < k; i++) if (c >> i & 1) printf("%d", i); printf("}"); } printf("\n");
  printf("max value = %lld / %lld = %.6f   (nodes %lld)   => criterion %s\n", bestV, D, (double)bestV / D, nodes, (bestV <= 0 && W0 <= 0) ? "HOLDS: Frankl (even AF-max) for every lattice with this Max-J closure" : "fails");
}

// Targeted test (notes 13.13): can a prescribed large set T be a top member of a translation-invariant hub design?
//
// Group G = Z_m x Z_n (n = 1: cyclic), hubs = G, each hub above a private atom. Rules are translation invariant: the
// pair {a, a+d} fires the hubs a + Phi(d), Phi(-d) = Phi(d) - d. The target family is the set of translates of T.
// Every translate of T is closed iff Phi(d) lies inside K(d) = intersection of the translates of T that contain 0
// and d. The search only uses such rules (a single target in K(d), or no rule), and it skips designs with an extreme
// point (Prop. 13.22: some Phi(d) must have a target other than 0 and d).
// N(T) = number of independent sets of the graph on the free points y outside T (y is free iff every pair {y, t},
// t in T, fires inside T; free y, y' are adjacent iff their pair fires outside T). N(empty) = number of independent
// sets of the rule graph (pairs that fire something). The necessary condition for T to be a top member is
// N(T) >= N(empty). The program hill-climbs on log2 N(T) - log2 N(empty).
// Success criterion (predefined): N(T) >= N(empty) with no extreme point; then the full fibre vector is checked with an
// independent program. Stop: time budget.
// Usage: ./targeted_T m n Ttype param seconds seed [free]    (free: maximise the number of free points instead)
//   Ttype: arc s | box s1xs2 (param "s1,s2") | random s | paley (m prime, n = 1: squares and 0) | file F (bitmask list)
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <string>
#include <random>
#include <chrono>
#include <unordered_map>
#include <cmath>
#include <algorithm>
using namespace std;
typedef unsigned __int128 u128;
typedef uint64_t u64;
static int m, n, k;
static vector<vector<int>> ADD;   // ADD[a][b] = a + b
static vector<int> NEG;
static int idx(int a, int b) { return ((a % m + m) % m) * n + ((b % n + n) % n); }

// count independent sets in a graph given by adjacency bitmasks (k <= 64), with memo
static unordered_map<u64, double> memo;
static vector<u64> ADJ;
static double cnt(u64 mask) {
  if (!mask) return 1;
  auto it = memo.find(mask); if (it != memo.end()) return it->second;
  // pick vertex of max degree in mask
  int best = -1, bd = -1;
  for (u64 r = mask; r; r &= r - 1) { int v = __builtin_ctzll(r); int d = __builtin_popcountll(ADJ[v] & mask); if (d > bd) { bd = d; best = v; } }
  double res;
  if (bd == 0) res = ldexp(1.0, __builtin_popcountll(mask));
  else res = cnt(mask & ~(1ULL << best)) + cnt(mask & ~(1ULL << best) & ~ADJ[best]);
  if (memo.size() < 4000000) memo[mask] = res;
  return res;
}
static double indep(const vector<u64> &adj, u64 verts) { ADJ = adj; memo.clear(); return cnt(verts); }

int main(int argc, char **argv) {
  m = atoi(argv[1]); n = atoi(argv[2]); k = m * n; string type = argv[3]; string param = argv[4];
  double secs = atof(argv[5]); int seed = atoi(argv[6]);
  bool FREEONLY = argc > 7 && string(argv[7]) == "free";   // objective: number of free points only (ignores N(empty))
  if (k > 64) { printf("k <= 64 only\n"); return 1; }
  ADD.assign(k, vector<int>(k)); NEG.assign(k, 0);
  for (int a = 0; a < k; a++) for (int b = 0; b < k; b++) ADD[a][b] = idx(a / n + b / n, a % n + b % n);
  for (int a = 0; a < k; a++) NEG[a] = idx(-(a / n), -(a % n));
  mt19937 rng(seed);
  u64 T = 0;
  if (type == "arc") { int s = atoi(param.c_str()); for (int i = 0; i < s; i++) T |= 1ULL << idx(i, 0); }
  else if (type == "box") { int s1 = atoi(param.c_str()), s2 = atoi(param.substr(param.find(',') + 1).c_str()); for (int i = 0; i < s1; i++) for (int j = 0; j < s2; j++) T |= 1ULL << idx(i, j); }
  else if (type == "random") { int s = atoi(param.c_str()); vector<int> p(k); for (int i = 0; i < k; i++) p[i] = i; shuffle(p.begin(), p.end(), rng); for (int i = 0; i < s; i++) T |= 1ULL << p[i]; }
  else if (type == "paley") { T = 1; for (int x = 1; x < m; x++) T |= 1ULL << (x * x % m); }
  else if (type == "mask") { T = strtoull(param.c_str(), 0, 16); }
  int s = __builtin_popcountll(T);
  auto shift = [&](u64 X, int j) { u64 Y = 0; for (u64 r = X; r; r &= r - 1) Y |= 1ULL << ADD[__builtin_ctzll(r)][j]; return Y; };
  vector<u64> tr(k); for (int j = 0; j < k; j++) tr[j] = shift(T, j);
  // K(d)
  vector<u64> K(k, ~0ULL >> (64 - k));
  for (int d = 1; d < k; d++) for (int j = 0; j < k; j++) if ((tr[j] & 1) && (tr[j] >> d & 1)) K[d] &= tr[j];
  printf("G = Z_%d x Z_%d, |T| = %d (%.4f of k), T = %llx\n", m, n, s, (double)s / k, (unsigned long long)T);
  int third = 0; for (int d = 1; d < k; d++) if (K[d] & ~(1ULL | (1ULL << d))) third++;
  printf("differences d with a third-party option in K(d): %d of %d\n", third, k - 1);
  if (!third) { printf("K(d) = {0, d} for all d: every closure-compatible design has an extreme point (Prop. 13.22). Done.\n"); return 0; }
  // representatives: d and -d paired; choose Phi(d) for d < NEG[d] (or d == NEG[d])
  vector<int> reps; for (int d = 1; d < k; d++) if (d <= NEG[d]) reps.push_back(d);
  vector<int> Phi(k, -1);   // single target offset, -1 = no rule
  auto setd = [&](int d, int x) { Phi[d] = x; int nd = NEG[d]; Phi[nd] = (x < 0) ? -1 : ADD[x][nd]; };
  auto opts = [&](int d) { vector<int> o; o.push_back(-1); for (u64 r = K[d]; r; r &= r - 1) { int x = __builtin_ctzll(r); if (d == NEG[d] && ADD[x][NEG[d]] != x) continue; o.push_back(x); } return o; };
  // self-paired d (2d = 0): Phi(d) = Phi(d) - d impossible for a single target unless d = 0; so only "no rule" or both x, x-d (skip: no rule)
  auto evaluate = [&](double &lNT, double &lNe, int &freeCount) {
    // target of pair {a, b}: a + Phi(b - a)
    vector<u64> ruleAdj(k, 0);
    for (int a = 0; a < k; a++) for (int b = 0; b < k; b++) if (a != b && Phi[ADD[b][NEG[a]]] >= 0) ruleAdj[a] |= 1ULL << b;
    auto tgt = [&](int a, int b) { int x = Phi[ADD[b][NEG[a]]]; return x < 0 ? -1 : ADD[a][x]; };
    u64 freeM = 0;
    for (int y = 0; y < k; y++) if (!(T >> y & 1)) {
      bool ok = true; for (u64 r = T; r && ok; r &= r - 1) { int t = __builtin_ctzll(r); int g = tgt(y, t); if (g >= 0 && !(T >> g & 1)) ok = false; }
      if (ok) freeM |= 1ULL << y;
    }
    vector<u64> adj(k, 0);
    for (u64 r = freeM; r; r &= r - 1) { int y = __builtin_ctzll(r); for (u64 q = freeM; q; q &= q - 1) { int z = __builtin_ctzll(q); if (z != y) { int g = tgt(y, z); if (g >= 0 && !(T >> g & 1)) adj[y] |= 1ULL << z; } } }
    freeCount = __builtin_popcountll(freeM);
    lNT = log2(indep(adj, freeM)); lNe = log2(indep(ruleAdj, ~0ULL >> (64 - k)));
  };
  auto hasThird = [&]() { for (int d = 1; d < k; d++) if (Phi[d] >= 0 && Phi[d] != 0 && Phi[d] != d) return true; return false; };
  auto t0 = chrono::steady_clock::now();
  auto elapsed = [&]() { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
  double best = -1e9; long long evals = 0;
  while (elapsed() < secs) {
    for (int d : reps) { auto o = opts(d); setd(d, o[rng() % o.size()]); }
    double a, b; int fc; evaluate(a, b, fc); evals++; double cur = hasThird() ? (FREEONLY ? fc + 1e-3 * (a - b) : a - b) : -1e9;
    for (int it = 0; it < 2000 && elapsed() < secs; it++) {
      auto old = Phi; int d = reps[rng() % reps.size()]; auto o = opts(d); setd(d, o[rng() % o.size()]);
      evaluate(a, b, fc); evals++;
      double key = hasThird() ? (FREEONLY ? fc + 1e-3 * (a - b) : a - b) : -1e9;
      if (key >= cur) { cur = key;
        if (key > best) { best = key; printf("[%.0fs, %lld evals] key %.3f  log2 N(T) - log2 N(empty) = %.3f  (N(T) = 2^%.2f, N(empty) = 2^%.2f, free points %d of %d)\n", elapsed(), evals, key, a - b, a, b, fc, k - s);
          if (a - b >= 0) { printf("CANDIDATE: Phi ="); for (int dd = 1; dd < k; dd++) printf(" %d", Phi[dd]); printf("\n"); }
          fflush(stdout); }
      } else Phi = old;
    }
  }
  printf("done: %lld evaluations, best log2 ratio %.3f\n", evals, best);
}

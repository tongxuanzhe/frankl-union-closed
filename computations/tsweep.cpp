// Betweenness sweep for the core C (notes 13.17). Cyclic group Z_k, hubs with private atoms, single-orbit top family
// {T + j}. If every translate of T is closed, a rule {a, a+d} can only fire inside K_T(d) (intersection of the translates
// containing 0 and d; Lemma 13.24), and with single targets that is the whole design space. For EVERY T with
// k/2 < |T| <= 0.618 k (Cor. 13.6) up to rotation and multiplication by units, and with some K_T(d) holding a third
// point (otherwise Prop. 13.22 applies), hill-climb the single-target rules Phi(d) in K_T(d) to maximise
//     deficit = log2 N(T) - log2 N(empty)     (N(T) >= N(empty) is necessary for T to be a top member).
// Designs with no third-party target are skipped (extreme points). Output: per T the best deficit; overall the T
// closest to the top. Success criterion (predefined): deficit >= 0; such a T is then checked in full (all fibres,
// exact level sums) by circ_tf eval, an independent program. Usage: ./tsweep k restarts steps seed
// Environment: LO, HI (range of |T|); ALL (also designs without a third-party target); VERBOSE (per-T lines);
// OBJQ1 (maximise log2 N(T) - log2 i(G[W]) instead, inequality (Q) of notes 13.17); COMPLETE (every difference
// d < k/2 carries a rule). Always reported: min slack of (P), max N(T) - i(G[W]), and the (false) bound N(T) <= 2 + m.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <random>
#include <unordered_map>
#include <unordered_set>
#include <cmath>
#include <algorithm>
using namespace std;
typedef uint32_t u32; typedef uint64_t u64;
static int k; static u32 FULL;
static u32 rot(u32 m, int s) { s = ((s % k) + k) % k; if (!s) return m; return ((m << s) | (m >> (k - s))) & FULL; }
static unordered_map<u32, double> memo; static vector<u32> ADJ;
static double cnt(u32 m) {
  if (!m) return 1;
  auto it = memo.find(m); if (it != memo.end()) return it->second;
  int best = -1, bd = -1;
  for (u32 t = m; t; t &= t - 1) { int v = __builtin_ctz(t); int d = __builtin_popcount(ADJ[v] & m); if (d > bd) { bd = d; best = v; } }
  double res = (bd == 0) ? ldexp(1.0, __builtin_popcount(m)) : cnt(m & ~(1u << best)) + cnt(m & ~(1u << best) & ~ADJ[best]);
  if (memo.size() < 2000000) memo[m] = res;
  return res;
}
static double indep(const vector<u32> &adj, u32 v) { ADJ = adj; memo.clear(); return cnt(v); }
static double lastNT, lastNe, lastGW; static int lastF, lastM;
static int gcd_(int a, int b) { return b ? gcd_(b, a % b) : a; }

int main(int argc, char **argv) {
  k = atoi(argv[1]); int restarts = atoi(argv[2]), steps = atoi(argv[3]); mt19937 rng(atoi(argv[4]));
  FULL = (k == 32) ? ~0u : ((1u << k) - 1);
  vector<int> units; for (int u = 1; u < k; u++) if (gcd_(u, k) == 1) units.push_back(u);
  auto mul = [&](u32 m, int u) { u32 r = 0; for (int i = 0; i < k; i++) if (m >> i & 1) r |= 1u << (i * u % k); return r; };
  auto canon = [&](u32 m) { u32 best = ~0u; for (int u : units) { u32 a = mul(m, u); for (int s = 0; s < k; s++) best = min(best, rot(a, s)); } return best; };
  int lo = k / 2 + 1, hi = (int)floor(0.618034 * k);
  if (getenv("LO")) lo = atoi(getenv("LO")); if (getenv("HI")) hi = atoi(getenv("HI"));
  bool ALL = getenv("ALL") != nullptr;   // also designs without a third-party target
  double minSlack = 1e18; u32 slackT = 0; double sNT = 0, sNe = 0; double minF2 = 1e18; u32 f2T = 0; double f2NT = 0; int f2M = 0; long long visited = 0; double gMaxNT = 0; double maxQ1 = -1e18, q1NT = 0, q1GW = 0; u32 q1T = 0;
  unordered_set<u32> seen; vector<u32> reps;
  for (u32 m = 0; m <= FULL; m++) { int c = __builtin_popcount(m); if (c < lo || c > hi || !(m & 1)) continue; u32 cm = canon(m); if (seen.insert(cm).second) reps.push_back(cm); if (m == FULL) break; }
  printf("k = %d, |T| in [%d, %d]: %zu classes of T\n", k, lo, hi, reps.size()); fflush(stdout);
  double globalBest = -1e9; u32 globalT = 0; int nontriv = 0; vector<int> globalPhi;
  vector<pair<double, u32>> table;
  for (u32 T : reps) {
    vector<u32> tr(k); for (int j = 0; j < k; j++) tr[j] = rot(T, j);
    vector<u32> K(k, FULL);
    for (int d = 1; d < k; d++) for (int j = 0; j < k; j++) if ((tr[j] & 1) && (tr[j] >> d & 1)) K[d] &= tr[j];
    bool third = false; for (int d = 1; d < k; d++) if (K[d] & ~(1u | (1u << d))) third = true;
    if (!third && !ALL) continue;
    nontriv++;
    vector<int> ds; for (int d = 1; 2 * d < k; d++) ds.push_back(d);   // d = k/2 (self-paired): no rule
    vector<vector<int>> opts(k);
    bool COMPLETE = getenv("COMPLETE") != nullptr;   // every difference carries a rule (N(empty) = k + 1 for odd k)
    for (int d : ds) { if (!COMPLETE) opts[d].push_back(-1); for (u32 r = K[d]; r; r &= r - 1) opts[d].push_back(__builtin_ctz(r)); }
    vector<int> Phi(k, -1);
    auto setd = [&](int d, int x) { Phi[d] = x; Phi[k - d] = (x < 0) ? -1 : ((x - d) % k + k) % k; };
    auto eval = [&](bool &hasThird) {
      hasThird = false; for (int d = 1; d < k; d++) if (Phi[d] >= 0 && Phi[d] != 0 && Phi[d] != d) hasThird = true;
      vector<u32> ruleAdj(k, 0);
      for (int a = 0; a < k; a++) for (int d = 1; d < k; d++) if (Phi[d] >= 0) ruleAdj[a] |= 1u << ((a + d) % k);
      auto tgt = [&](int a, int b) { int d = ((b - a) % k + k) % k; return Phi[d] < 0 ? -1 : (a + Phi[d]) % k; };
      u32 F = 0;
      for (int y = 0; y < k; y++) if (!(T >> y & 1)) { bool ok = true; for (u32 r = T; r && ok; r &= r - 1) { int g = tgt(y, __builtin_ctz(r)); if (g >= 0 && !(T >> g & 1)) ok = false; } if (ok) F |= 1u << y; }
      vector<u32> adj(k, 0);
      for (u32 r = F; r; r &= r - 1) { int y = __builtin_ctz(r); for (u32 s = F; s; s &= s - 1) { int z = __builtin_ctz(s); if (z != y) { int g = tgt(y, z); if (g >= 0 && !(T >> g & 1)) adj[y] |= 1u << z; } } }
      lastM = 0; for (int d = 1; d < k; d++) if (Phi[d] < 0) lastM++;
      lastNT = indep(adj, F); lastGW = indep(ruleAdj, FULL & ~T); lastNe = indep(ruleAdj, FULL); lastF = __builtin_popcount(F);
      if (getenv("OBJQ1")) return log2(lastNT) - log2(lastGW);
      return log2(lastNT) - log2(lastNe);
    };
    double best = -1e9; vector<int> bestPhi; double bNT = 0, bNe = 0; int bF = 0; double maxNT = 0; int maxF = 0;
    for (int rs = 0; rs < restarts; rs++) {
      for (int d : ds) setd(d, opts[d][rng() % opts[d].size()]);
      bool h; double cur = eval(h); if (!h && !ALL) cur = -1e9;
      for (int st = 0; st < steps; st++) {
        auto old = Phi; int d = ds[rng() % ds.size()]; setd(d, opts[d][rng() % opts[d].size()]);
        double v = eval(h); if (!h && !ALL) v = -1e9;
        if (h) { maxNT = max(maxNT, lastNT); maxF = max(maxF, lastF); if (lastNT > gMaxNT) gMaxNT = lastNT; }
        { double q = lastNT - lastGW; if (q > maxQ1) { maxQ1 = q; q1T = T; q1NT = lastNT; q1GW = lastGW; } }
        { visited++; double s2 = 2 + lastM - lastNT; if (s2 < minF2) { minF2 = s2; f2T = T; f2NT = lastNT; f2M = lastM; } }
        { double sl = 2 * (lastNe - 1) - k * lastNT; if (sl < minSlack) { minSlack = sl; slackT = T; sNT = lastNT; sNe = lastNe; } }
        if (v >= cur) { cur = v; if (v > best) { best = v; bestPhi = Phi; bNT = lastNT; bNe = lastNe; bF = lastF; } } else Phi = old;
      }
    }
    table.push_back({best, T});
    if (getenv("VERBOSE")) printf("T %x |T| %d best deficit %.3f: N(T) %.0f N(empty) %.0f |F| %d; over all visited designs max N(T) %.0f max |F| %d\n", T, __builtin_popcount(T), best, bNT, bNe, bF, maxNT, maxF);
    if (best > globalBest) { globalBest = best; globalT = T; globalPhi = bestPhi; }
    if (best >= 0) { printf("CANDIDATE T = %x deficit %.3f Phi:", T, best); for (int d = 1; 2 * d <= k; d++) printf(" %d", bestPhi[d]); printf("\n"); fflush(stdout); }
  }
  printf("(Q1) N(T) <= i(G[W]): max N(T) - i(G[W]) = %.0f at T = %x (N(T) %.0f, i(G[W]) %.0f)\n", maxQ1, q1T, q1NT, q1GW);
  if (getenv("COMPLETE")) printf("complete rules: max N(T) over visited designs with a third-party target = %.0f\n", gMaxNT);
  printf("candidate (F2) N(T) <= 2 + m: %lld designs, min slack %.0f at T = %x (N(T) %.0f, m %d)\n", visited, minF2, f2T, f2NT, f2M);
  printf("candidate inequality (P) 2(N(empty) - 1) >= k N(T): min slack %.0f at T = %x (N(T) %.0f, N(empty) %.0f)\n", minSlack, slackT, sNT, sNe);
  sort(table.rbegin(), table.rend());
  printf("%d classes with a third-party option; best deficit %.3f at T = %x (|T| = %d)\n", nontriv, globalBest, globalT, __builtin_popcount(globalT));
  for (int i = 0; i < (int)table.size() && i < 8; i++) printf("  deficit %.3f  T = %x  |T| = %d\n", table[i].first, table[i].second, __builtin_popcount(table[i].second));
  if (!globalPhi.empty()) { printf("best Phi(1..%d):", (k - 1) / 2); for (int d = 1; 2 * d < k; d++) printf(" %d", globalPhi[d]); printf("\n"); }
}

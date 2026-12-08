// Second, independent exhaustive check of the quantitative lemma of notes 13.17 (first program: pexact.cpp).
// Class: hubs Z_k (k odd), private atoms, translation-invariant single-target pair rules: the pair {a, a+d} fires
// a + phi(d), phi(-d) = phi(d) - d, or carries no rule. For every T with |T| >= (k+1)/2, up to rotation only (no
// multiplication by units, unlike pexact), and every rule system for which T is closed, check N(T) < N(empty) and
// record the minimum of 2 (N(empty) - 1) - k N(T)  (inequality (P)).
// Different method from pexact: T closed is tested directly on all pairs of T (not via K_T); N(T) is computed from
// the free points of T and the independent sets of their conflict graph (Lemma 13.32 (b), (c)); N(empty) is the
// number of independent sets of the circulant rule graph, by recursive branching. Designs are enumerated by a DFS
// that prunes as soon as a chosen phi(d) breaks the closure of T. Usage: ./pcheck k
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <functional>
#include <vector>
#include <map>
#include <set>
using namespace std;
typedef uint32_t u32;
int k; u32 FULL;
u32 rot(u32 m, int s) { s = ((s % k) + k) % k; if (!s) return m; return ((m << s) | (m >> (k - s))) & FULL; }
long long indep(const vector<u32> &adj, u32 m) {   // independent subsets of m
  if (!m) return 1;
  int v = -1, best = -1;
  for (u32 t = m; t; t &= t - 1) { int u = __builtin_ctz(t); int dg = __builtin_popcount(adj[u] & m); if (dg > best) { best = dg; v = u; } }
  if (best == 0) return 1LL << __builtin_popcount(m);
  return indep(adj, m & ~(1u << v)) + indep(adj, m & ~(1u << v) & ~adj[v]);
}
map<u32, long long> cacheE;
long long Nempty(u32 Dset) {   // Dset: differences with a rule (symmetric)
  auto it = cacheE.find(Dset); if (it != cacheE.end()) return it->second;
  vector<u32> adj(k); for (int a = 0; a < k; a++) adj[a] = rot(Dset, a);
  long long r = indep(adj, FULL); cacheE[Dset] = r; return r;
}
int main(int argc, char **argv) {
  k = atoi(argv[1]); FULL = (1u << k) - 1; int H = (k - 1) / 2;
  if (k % 2 == 0) { printf("odd k only\n"); return 1; }
  set<u32> reps;
  for (u32 m = 1; m < FULL; m += 2) { if (2 * __builtin_popcount(m) < k) continue; u32 b = m; for (int s = 1; s < k; s++) b = min(b, rot(m, s)); reps.insert(b); }
  long long designs = 0, fails = 0; long long minSlack = 1LL << 60; u32 sT = 0; long long sNT = 0, sNe = 0;
  for (u32 T : reps) {
    vector<int> phi(k, -1);   // phi[d] for d = 1..k-1, -1 = no rule
    // closure of T under the class d alone: for t, t+d in T the target t + phi(d) in T (and the mirrored pair)
    auto classOK = [&](int d) {
      for (int t = 0; t < k; t++) if ((T >> t & 1) && (T >> ((t + d) % k) & 1)) if (!(T >> ((t + phi[d]) % k) & 1)) return false;
      return true;
    };
    vector<int> ds; for (int d = 1; d <= H; d++) ds.push_back(d);
    // DFS
    vector<int> choice(H + 1, -2);
    auto evaluate = [&]() {
      designs++;
      u32 Dset = 0; for (int d = 1; d < k; d++) if (phi[d] >= 0) Dset |= 1u << d;
      u32 W = FULL & ~T, F = 0;
      for (int y = 0; y < k; y++) if (W >> y & 1) {
        bool ok = true;
        for (int t = 0; t < k && ok; t++) if (T >> t & 1) { int d = ((t - y) % k + k) % k; if (phi[d] >= 0 && !(T >> ((y + phi[d]) % k) & 1)) ok = false; }
        if (ok) F |= 1u << y;
      }
      vector<u32> adj(k, 0);
      for (int y = 0; y < k; y++) if (F >> y & 1) for (int z = 0; z < k; z++) if (z != y && (F >> z & 1)) { int d = ((z - y) % k + k) % k; if (phi[d] >= 0 && !(T >> ((y + phi[d]) % k) & 1)) adj[y] |= 1u << z; }
      long long NT = indep(adj, F), Ne = Nempty(Dset);
      if (NT >= Ne) { fails++; printf("FAIL T %x N(T) %lld N(empty) %lld\n", T, NT, Ne); }
      long long sl = 2 * (Ne - 1) - (long long)k * NT; if (sl < minSlack) { minSlack = sl; sT = T; sNT = NT; sNe = Ne; }
    };
    // recursive enumeration over d = 1..H
    vector<int> stackD;
    function<void(int)> rec = [&](int i) {
      if (i > H) { evaluate(); return; }
      phi[i] = phi[k - i] = -1; rec(i + 1);
      for (int c = 0; c < k; c++) {
        phi[i] = c; phi[k - i] = ((c - i) % k + k) % k;
        if (classOK(i) && classOK(k - i)) rec(i + 1);
      }
      phi[i] = phi[k - i] = -1;
    };
    rec(1);
  }
  printf("k = %d: %zu rotation classes of T with |T| >= %d, %lld (T, design) pairs; N(T) >= N(empty): %lld\n", k, reps.size(), (k + 1) / 2, designs, fails);
  printf("min 2(N(empty)-1) - k N(T) = %lld at T = %x (N(T) %lld, N(empty) %lld)\n", minSlack, sT, sNT, sNe);
}

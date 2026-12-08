// Projective-plane hub lattices (notes 13.11): a candidate counterexample to H1, H1'' and V3m.
//
// Private-atom hub model on Z_p, p = q^2 + q + 1. B is a perfect (p, q+1, 1) difference set with 0 in B. Lines are
// L_g = B + g, and line L_g has "absorber" g. Hub g lies above its own atom x_g. The join of two atoms x_a, x_b
// lies above m_t, where t is the absorber of the unique line through a and b (t may equal a or b).
// Closed sets of the lattice are the pairs (Z, S) of a hub set Z and an atom set S with
//     t(S) subset of Z subset of S,     t(S) = { absorber of line(a, b) : a != b in S },
// so N(Z) = #{S : Z subset of S, t(S) subset of Z}. (In this model "closed atom set" means t(S) subset of S.)
//
// This program enumerates every closed atom set S by depth-first search with canonical extension (each closed
// set is generated once, from its closure-minimal generator order). For each S it adds 1 to N(Z) for every Z in
// [t(S), S]. It reports n, N(empty), N_max, the top family and the hubs it covers. It also checks that B is a
// perfect difference set and that translation by 1 maps the top family to itself.
// Usage: ./singer_hub q      (q in {2, 3, 4, 5, 7})
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <unordered_map>
#include <map>
#include <algorithm>
using namespace std;
typedef uint64_t u64;
static int p;
static vector<vector<int>> tgt;           // absorber of the line through a, b

static u64 targets(u64 S) {
  u64 t = 0;
  for (u64 r = S; r; r &= r - 1) { int a = __builtin_ctzll(r); for (u64 s = r & (r - 1); s; s &= s - 1) t |= 1ULL << tgt[a][__builtin_ctzll(s)]; }
  return t;
}
static u64 closure(u64 S) { while (true) { u64 T = S | targets(S); if (T == S) return S; S = T; } }

int main(int argc, char **argv) {
  int q = atoi(argv[1]);
  map<int, vector<int>> DS = { {2, {0, 1, 3}}, {3, {0, 1, 3, 9}}, {4, {0, 1, 4, 14, 16}}, {5, {0, 1, 3, 8, 12, 18}}, {7, {0, 1, 3, 13, 32, 36, 43, 52}} };
  p = q * q + q + 1; vector<int> B = DS[q];
  // check: perfect difference set
  vector<int> cnt(p, 0);
  for (int a : B) for (int b : B) if (a != b) cnt[((a - b) % p + p) % p]++;
  for (int d = 1; d < p; d++) if (cnt[d] != 1) { printf("not a perfect difference set (d=%d count %d)\n", d, cnt[d]); return 1; }
  tgt.assign(p, vector<int>(p, -1));
  for (int g = 0; g < p; g++) for (int a : B) for (int b : B) if (a != b) { int x = (a + g) % p, y = (b + g) % p; if (tgt[x][y] != -1) { printf("pair in two lines\n"); return 1; } tgt[x][y] = g; }
  for (int x = 0; x < p; x++) for (int y = 0; y < p; y++) if (x != y && tgt[x][y] < 0) { printf("pair in no line\n"); return 1; }
  // enumerate closed sets: S closed iff closure(S) == S. Next-closure (Ganter) in lectic order.
  unordered_map<u64, long long> N; long long n = 0, closedCount = 0;
  u64 full = (p == 64) ? ~0ULL : ((1ULL << p) - 1);
  u64 A = closure(0);
  while (true) {
    closedCount++;
    u64 t = targets(A);
    // every Z with t subset Z subset A
    u64 fr = A & ~t, sub = fr;
    while (true) { N[t | sub]++; n++; if (!sub) break; sub = (sub - 1) & fr; }
    if (A == full) break;
    bool found = false;
    for (int i = p - 1; i >= 0; i--) {
      if (A >> i & 1) continue;
      u64 low = A & ((1ULL << i) - 1);
      u64 Bc = closure(low | (1ULL << i));
      if ((Bc & ((1ULL << i) - 1)) == low) { A = Bc; found = true; break; }
    }
    if (!found) break;
  }
  long long Nmax = 0; for (auto &kv : N) Nmax = max(Nmax, kv.second);
  vector<u64> top; u64 cover = 0; for (auto &kv : N) if (kv.second == Nmax) { top.push_back(kv.first); cover |= kv.first; }
  sort(top.begin(), top.end());
  auto rot = [&](u64 Z) { return ((Z << 1) | (Z >> (p - 1))) & full; };
  bool inv = true; for (u64 Z : top) if (!binary_search(top.begin(), top.end(), rot(Z))) inv = false;
  map<int, int> sizes; for (u64 Z : top) sizes[__builtin_popcountll(Z)]++;
  printf("q=%d p=%d  closed atom sets %lld  n=%lld  closed hub sets %zu\n", q, p, closedCount, n, N.size());
  printf("N(empty)=%lld  N({0})=%lld  N_max=%lld  |top family|=%zu  sizes:", N[0], N[1], Nmax, top.size());
  for (auto &kv : sizes) printf(" %d:%d", kv.first, kv.second);
  printf("\nhubs covered by the top family: %d of %d; top family translation-invariant: %s\n", __builtin_popcountll(cover), p, inv ? "yes" : "no");
  printf("H1 %s\n", __builtin_popcountll(cover) == p ? "FAILS (every hub lies in a top member)" : "holds");
  // (TF): every hub in more than half of the top members?
  bool tf = true; for (int h = 0; h < p; h++) { int c = 0; for (u64 Z : top) if (Z >> h & 1) c++; if (2 * c <= (int)top.size()) tf = false; }
  printf("(TF) violated: %s\n", tf ? "YES" : "no");
  // Frankl on L itself: |up m_g| = sum over Z containing g of N(Z); the same for every g by symmetry
  long long up0 = 0; for (auto &kv : N) if (kv.first & 1) up0 += kv.second;
  printf("|up m_0| / n = %lld / %lld = %.4f\n", up0, n, (double)up0 / n);
}

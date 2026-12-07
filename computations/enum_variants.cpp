// enum_variants.cpp  (= enum_lattices.cpp + diagnostics for the variants of MK3)
//
// Additional per-lattice diagnostics (see papers/MK3_PAIR_SUM_NOTES.md):
//   V1  MaxJ-MK3: an MK3 pair among the maximal join-irreducibles
//   V3  MK3 pair whose join is not the top (when such pairs exist)
//   V4  pair with 2|up(u v v)| <= |N(u,v)|
//   V5  MK3 pair of incomparable join-irreducibles (when such pairs exist)
//   V6  MK3 pair whose join is a coatom (when such pairs exist)
//   complement criterion (Prop. 2.9), any pair / maximal pair
//   T-criterion on the closure space of maximal join-irreducibles (Cor. 2.11),
//   tabulated by |Max J|
//   |Max J| = 3: every pair of maximal join-irreducibles is an MK3 pair (Cor. 2.10)
//
//
// Exhaustive generation of all finite lattices up to isomorphism, by
// canonical augmentation (McKay) along the following elementary fact:
//
//   If u is a join-irreducible element of a finite lattice L, then L \ {u}
//   is a join-subsemilattice of L containing the bottom, hence a lattice.
//
// Conversely every lattice of size n >= 2 is obtained from a lattice P of
// size n-1 by adding one new element u with
//   * a unique lower cover p in P   (so u is join-irreducible),
//   * an up-set U of P with U contained in (up p) \ {p}  (the elements above u),
// such that for every x in P with x not <= p, the set U intersected with
// (up x) has a least element (this is the join u v x).  If U is empty then p
// must be the top of P (u becomes the new top).
//
// Isomorph rejection: a child C = P + u is accepted iff u lies in the
// Aut(C)-orbit of the canonical deletion element of C (the join-irreducible
// with the lexicographically largest invariant, ties broken by nauty's
// canonical labelling).  Children of one parent are de-duplicated locally.
//
// For every generated lattice we evaluate
//   Frankl : min_{u in J(L)} |up u| <= |L|/2
//   MK3    : exist u != v in J(L) with |up u| + |up v| <= |L|
//   MK3_3  : exist distinct u,v,w in J(L) with |up u|+|up v|+|up w| <= 3|L|/2
//            (a diagnostic strengthening, only to measure how much room MK3 has)
//
// Build: g++ -O2 -std=c++17 -DWORDSIZE=64 -DMAXN=WORDSIZE enum_lattices.cpp \
//            -I/usr/include/x86_64-linux-gnu -lnautyL1 -o enum_lattices
// Usage: ./enum_lattices NMAX [failfile [SPLIT_SIZE PART NPARTS [DUMP_SLACK DUMP_MINN]]]
//   (use SPLIT_SIZE 0 PART 0 NPARTS 1 for a single unsplit run)
//
// Expected counts (OEIS A006966): 1,1,1,1,2,5,15,53,222,1078,5994,37622,
//   262776,2018305,16873364,...

#include <nauty/nauty.h>
#include <nauty/nautinv.h>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <vector>
#include <set>
#include <algorithm>
#include <string>
#include <functional>

typedef uint32_t mask;
static inline int pc(mask x) { return __builtin_popcount(x); }

struct Lat {
  int n;
  mask up[MAXN];    // up[i]   = { j : j >= i }  (includes i)
  mask down[MAXN];  // down[i] = { j : j <= i }  (includes i)
};

static int NMAX;
static int SPLIT = 0, PART = 0, NPARTS = 1;
static long long splitCounter = 0;
static long long cnt[MAXN + 1];
static long long mk3fail[MAXN + 1], franklfail[MAXN + 1], mk33fail[MAXN + 1];
static long long mk3tight[MAXN + 1];
static int mk3maxSlack[MAXN + 1];   // max over lattices of (best pair sum - n); MK3 fails iff > 0
static FILE *failf = nullptr;
static int DUMP_SLACK = 1;      // dump lattices whose MK3 slack >= DUMP_SLACK
static int DUMP_MINN = 1;       // ... and size >= DUMP_MINN
static long long mk3near[MAXN + 1]; // slack == -1

static inline int topOf(const Lat &L) {
  for (int i = 0; i < L.n; i++) if (pc(L.up[i]) == 1) return i;
  return -1;
}
static inline int botOf(const Lat &L) {
  for (int i = 0; i < L.n; i++) if (pc(L.down[i]) == 1) return i;
  return -1;
}
static inline mask lowerCovers(const Lat &L, int x) {
  mask D = L.down[x] & ~(1u << x), r = 0;
  for (mask t = D; t; t &= t - 1) {
    int y = __builtin_ctz(t);
    if ((L.up[y] & D) == (1u << y)) r |= 1u << y;
  }
  return r;
}
static inline mask upperCovers(const Lat &L, int x) {
  mask U = L.up[x] & ~(1u << x), r = 0;
  for (mask t = U; t; t &= t - 1) {
    int y = __builtin_ctz(t);
    if ((L.down[y] & U) == (1u << y)) r |= 1u << y;
  }
  return r;
}
static inline bool isJI(const Lat &L, int x) {
  if (pc(L.down[x]) == 1) return false;  // bottom
  return pc(lowerCovers(L, x)) == 1;
}

static void printLat(FILE *f, const Lat &L, const char *tag) {
  fprintf(f, "%s n=%d covers:", tag, L.n);
  for (int x = 0; x < L.n; x++) {
    mask c = upperCovers(L, x);
    for (mask t = c; t; t &= t - 1) fprintf(f, " %d<%d", x, __builtin_ctz(t));
  }
  fprintf(f, "\n");
  fflush(f);
}

static long long tcrit[MAXN+1][8], tcritfail[MAXN+1][8];
static long long v7fail[MAXN+1], v8fail[MAXN+1], mj3[MAXN+1], mj3all[MAXN+1], mjhist[MAXN+1][8], v7byk[MAXN+1][8];
static long long v1fail[MAXN+1], v3fail[MAXN+1], v4fail[MAXN+1], v5fail[MAXN+1], v6fail[MAXN+1];
static void variants(const Lat &L) {
  int n = L.n;
  std::vector<int> J;
  for (int x = 0; x < n; x++) if (isJI(L, x)) J.push_back(x);
  if (J.size() < 2) return;
  int top = -1; for (int i = 0; i < n; i++) if (pc(L.up[i]) == 1) top = i;
  // join of x,y : least element of up[x]&up[y]
  auto join = [&](int x, int y) { mask M = L.up[x] & L.up[y]; for (mask t = M; t; t &= t-1) { int z = __builtin_ctz(t); if (L.up[z] == M) return z; } return -1; };
  // V1: pair among maximal JIs
  std::vector<int> MJ;
  for (int x : J) { bool mx = true; for (int y : J) if (y != x && (L.up[x] >> y & 1)) mx = false; if (mx) MJ.push_back(x); }
  bool v1 = false;
  for (size_t i = 0; i < MJ.size(); i++) for (size_t j = i+1; j < MJ.size(); j++)
    if (pc(L.up[MJ[i]]) + pc(L.up[MJ[j]]) <= n) v1 = true;
  if (MJ.size() >= 2 && !v1) v1fail[n]++;
  // complement criterion: pair u!=v in J with e = join(J \ down(u v v)) not >= u and not >= v
  {
    auto joinSet = [&](mask S) { mask U = (n==32)?0xFFFFFFFFu:((1u<<n)-1); for (mask t = S; t; t &= t-1) U &= L.up[__builtin_ctz(t)]; for (mask t = U; t; t &= t-1) { int z = __builtin_ctz(t); if (L.up[z] == U) return z; } return -1; };
    mask Jm = 0; for (int x : J) Jm |= 1u << x;
    int bot = -1; for (int i = 0; i < n; i++) if (pc(L.down[i]) == 1) bot = i;
    bool v7 = false, v8 = false;
    for (size_t i = 0; i < J.size() && !(v7 && v8); i++) for (size_t j = i+1; j < J.size(); j++) {
      int u = J[i], v = J[j];
      int c = join(u, v);
      mask rest = Jm & ~L.down[c];
      int e = rest ? joinSet(rest) : bot;
      bool ok = !((L.up[u] >> e) & 1) && !((L.up[v] >> e) & 1);
      if (ok) { v7 = true; bool um = std::find(MJ.begin(), MJ.end(), u) != MJ.end(), vm = std::find(MJ.begin(), MJ.end(), v) != MJ.end(); if (um && vm) v8 = true; }
    }
    int k = MJ.size() < 7 ? (int)MJ.size() : 7;
    mjhist[n][k]++;
    // T-criterion on the closure space of maximal JIs (Cor. 2.11)
    if (MJ.size() >= 2) {
      int K = MJ.size();
      auto mS = [&](int S) { mask Ss = 0; for (int l = 0; l < K; l++) if (S >> l & 1) Ss |= 1u << MJ[l]; return Ss ? joinSet(Ss) : bot; };
      auto cl = [&](int S) { int z = mS(S); int r = 0; for (int l = 0; l < K; l++) if ((L.up[MJ[l]] >> z) & 1) r |= 1 << l; return r; };
      bool any = false;
      for (int i = 0; i < K && !any; i++) for (int j = i+1; j < K; j++) {
        int T = ((1 << K) - 1) & ~cl((1 << i) | (1 << j));
        int c = cl(T);
        if (!(c >> i & 1) && !(c >> j & 1)) { any = true; break; }
      }
      tcrit[n][k]++;
      if (!any) tcritfail[n][k]++;
    }
    if (!v7) { v7fail[n]++; v7byk[n][k]++; }
    if (MJ.size() >= 2 && !v8) v8fail[n]++;
    if (MJ.size() == 3) { mj3[n]++; bool all = true; for (size_t i = 0; i < 3; i++) for (size_t j = i+1; j < 3; j++) if (pc(L.up[MJ[i]]) + pc(L.up[MJ[j]]) > n) all = false; if (all) mj3all[n]++; }
  }
  // V3: MK3 pair whose join is NOT top  (pairs joining to top are automatic)
  // V4: pair with 2|up(u v v)| <= |N(u,v)|  (strengthening)
  // V5: pair of incomparable JIs (antichain pair)
  // V6: pair with u v v a coatom
  bool v3 = false, v4 = false, v5 = false, v6 = false, anyNonTop = false, anyInc = false, anyCo = false;
  for (size_t i = 0; i < J.size(); i++) for (size_t j = i+1; j < J.size(); j++) {
    int u = J[i], v = J[j];
    int w = join(u, v);
    int s = pc(L.up[u]) + pc(L.up[v]);
    int N = n - pc(L.up[u] | L.up[v]);
    bool inc = !((L.up[u] >> v) & 1) && !((L.up[v] >> u) & 1);
    bool co = (pc(L.up[w]) == 2);
    if (w != top) { anyNonTop = true; if (s <= n) v3 = true; }
    if (2 * pc(L.up[w]) <= N) v4 = true;
    if (inc) { anyInc = true; if (s <= n) v5 = true; }
    if (co) { anyCo = true; if (s <= n) v6 = true; }
  }
  if (anyNonTop && !v3) v3fail[n]++;
  if (!v4) v4fail[n]++;
  if (anyInc && !v5) v5fail[n]++;
  if (anyCo && !v6) v6fail[n]++;
}

// Evaluate the conjectures on L.
static void evaluate(const Lat &L) {
  int n = L.n;
  cnt[n]++;
  if (n < 2) return;
  std::vector<int> ups;
  for (int x = 0; x < n; x++) if (isJI(L, x)) ups.push_back(pc(L.up[x]));
  std::sort(ups.begin(), ups.end());
  if (2 * ups[0] > n) { franklfail[n]++; if (failf) printLat(failf, L, "FRANKL_FAIL"); }
  if (ups.size() >= 2) {
    int s = ups[0] + ups[1];
    int slack = s - n;
    if (slack > mk3maxSlack[n]) mk3maxSlack[n] = slack;
    if (slack == 0) mk3tight[n]++;
    if (slack == -1) mk3near[n]++;
    if (slack > 0) { mk3fail[n]++; if (failf) printLat(failf, L, "MK3_FAIL"); }
    else if (slack >= DUMP_SLACK && n >= DUMP_MINN && failf) {
      char tag[64]; snprintf(tag, sizeof tag, "MK3_SLACK_%d", slack); printLat(failf, L, tag);
    }
  }
  if (ups.size() >= 3) {
    int s = ups[0] + ups[1] + ups[2];
    if (2 * s > 3 * n) { mk33fail[n]++; }
  }
  variants(L);
}

// invariant used for choosing canonical deletion candidates & colouring
static inline long long inv(const Lat &L, int x) {
  return (long long)pc(L.down[x]) * 4096 + (long long)pc(L.up[x]) * 64 +
         pc(upperCovers(L, x));
}

static DEFAULTOPTIONS_DIGRAPH(nopts);

// Run nauty on L. Fill orbits, lab (canonical order), and canonical graph.
static void runNauty(const Lat &L, int *lab, int *orbits, graph *cg) {
  int n = L.n, m = 1;
  graph g[MAXN];
  int ptn[MAXN];
  statsblk stats;
  EMPTYGRAPH(g, m, n);
  for (int i = 0; i < n; i++) {
    mask t = L.up[i] & ~(1u << i);
    for (; t; t &= t - 1) ADDONEARC(g, i, __builtin_ctz(t), m);
  }
  std::vector<std::pair<long long, int>> v(n);
  for (int i = 0; i < n; i++) v[i] = {inv(L, i), i};
  std::sort(v.begin(), v.end());
  for (int i = 0; i < n; i++) {
    lab[i] = v[i].second;
    ptn[i] = (i + 1 < n && v[i + 1].first == v[i].first) ? 1 : 0;
  }
  nopts.getcanon = TRUE;
  nopts.defaultptn = FALSE;
  densenauty(g, lab, ptn, orbits, &nopts, &stats, m, n, cg);
}

static void dfs(const Lat &P);

// Try to accept child C whose new element is u = C.n-1.
// Returns true and fills canonical graph if accepted.
static bool acceptChild(const Lat &C, std::vector<uint64_t> &canon) {
  int n = C.n, u = n - 1;
  // candidate set: join-irreducibles with maximal invariant
  long long best = -1;
  mask cand = 0;
  for (int x = 0; x < n; x++) {
    if (!isJI(C, x)) continue;
    long long iv = inv(C, x);
    if (iv > best) { best = iv; cand = 1u << x; }
    else if (iv == best) cand |= 1u << x;
  }
  if (!(cand >> u & 1)) return false;
  int lab[MAXN], orbits[MAXN];
  graph cg[MAXN];
  if (pc(cand) == 1) {
    // u is the unique candidate: accepted; still need canonical form for dedup
    runNauty(C, lab, orbits, cg);
  } else {
    runNauty(C, lab, orbits, cg);
    int v = -1;
    for (int i = 0; i < n; i++) if (cand >> lab[i] & 1) { v = lab[i]; break; }
    if (orbits[v] != orbits[u]) return false;
  }
  canon.assign(cg, cg + n);
  return true;
}

static void extendAll(const Lat &P) {
  int n = P.n;
  int top = topOf(P);
  std::set<std::vector<uint64_t>> seen;
  for (int p = 0; p < n; p++) {
    mask Q = P.up[p] & ~(1u << p);
    // elements of Q in a fixed order
    int q[MAXN], nq = 0;
    for (mask t = Q; t; t &= t - 1) q[nq++] = __builtin_ctz(t);
    // elements x not <= p
    mask notBelowP = ((n == 32) ? 0xFFFFFFFFu : ((1u << n) - 1)) & ~P.down[p];
    // enumerate antichains of Q via explicit stack recursion
    std::vector<int> chosen;
    // recursive lambda
    std::function<void(int, mask, mask)> rec;
    rec = [&](int i, mask anti, mask Uset) {
      if (i == nq) {
        if (Uset == 0 && p != top) return;
        // lattice condition
        for (mask t = notBelowP; t; t &= t - 1) {
          int x = __builtin_ctz(t);
          mask M = Uset & P.up[x];
          if (!M) return;
          bool ok = false;
          for (mask s = M; s; s &= s - 1) {
            int mm = __builtin_ctz(s);
            if (P.up[mm] == M) { ok = true; break; }
          }
          if (!ok) return;
        }
        // build child
        Lat C;
        C.n = n + 1;
        int u = n;
        for (int x = 0; x < n; x++) { C.up[x] = P.up[x]; C.down[x] = P.down[x]; }
        C.up[u] = Uset | (1u << u);
        C.down[u] = P.down[p] | (1u << u);
        for (mask t = Uset; t; t &= t - 1) C.down[__builtin_ctz(t)] |= 1u << u;
        for (mask t = P.down[p]; t; t &= t - 1) C.up[__builtin_ctz(t)] |= 1u << u;
        std::vector<uint64_t> canon;
        if (!acceptChild(C, canon)) return;
        if (!seen.insert(canon).second) return;
        dfs(C);
        return;
      }
      int y = q[i];
      // option 1: do not put y in antichain
      rec(i + 1, anti, Uset);
      // option 2: put y in antichain if incomparable with all chosen
      if ((P.up[y] & anti) == 0 && (P.down[y] & anti) == 0) {
        rec(i + 1, anti | (1u << y), Uset | P.up[y]);
      }
    };
    rec(0, 0, 0);
  }
}

static void dfs(const Lat &P) {
  if (SPLIT && P.n == SPLIT) {
    long long id = splitCounter++;
    if (id % NPARTS != PART) return;
  }
  if (!SPLIT || P.n >= SPLIT) evaluate(P);
  if (P.n < NMAX) extendAll(P);
}

int main(int argc, char **argv) {
  if (argc < 2) { fprintf(stderr, "usage: %s NMAX [failfile [SPLIT PART NPARTS]]\n", argv[0]); return 1; }
  NMAX = atoi(argv[1]);
  if (NMAX > 31) { fprintf(stderr, "NMAX too large\n"); return 1; }
  const char *ff = (argc >= 3) ? argv[2] : "failures.txt";
  if (argc >= 6) { SPLIT = atoi(argv[3]); PART = atoi(argv[4]); NPARTS = atoi(argv[5]); }
  if (argc >= 8) { DUMP_SLACK = atoi(argv[6]); DUMP_MINN = atoi(argv[7]); }
  for (int i = 0; i <= MAXN; i++) mk3maxSlack[i] = -1000000;
  failf = fopen(ff, "w");
  nopts.getcanon = TRUE;
  Lat one;
  one.n = 1; one.up[0] = 1; one.down[0] = 1;
  dfs(one);
  printf("# n  lattices  frankl_fail  mk3_fail  mk3_tight(slack=0)  mk3_max_slack  mk3_3_fail  mk3_slack=-1\n");
  for (int n = 1; n <= NMAX; n++) {
    if (SPLIT && n < SPLIT) continue;
    printf("%2d %12lld %6lld %8lld %10lld %4d %8lld %10lld | V1maxJ %lld V3nontop %lld V4strong %lld V5antichain %lld V6coatom %lld\n", n, cnt[n], franklfail[n], mk3fail[n],
           mk3tight[n], (n >= 3 ? mk3maxSlack[n] : 0), mk33fail[n], mk3near[n], v1fail[n], v3fail[n], v4fail[n], v5fail[n], v6fail[n]);
  }
  for (int n = 3; n <= NMAX; n++) {
    printf("n=%2d complement-criterion fails (any pair): %lld, (maximal pair): %lld | |MaxJ|=3: %lld lattices, all pairs MK3: %lld | fails by |MaxJ|:", n, v7fail[n], v8fail[n], mj3[n], mj3all[n]);
    for (int k = 0; k < 8; k++) printf(" k%d:%lld/%lld", k, v7byk[n][k], mjhist[n][k]);
    printf("\n   T-criterion fails by |MaxJ|:");
    for (int k = 0; k < 8; k++) printf(" k%d:%lld/%lld", k, tcritfail[n][k], tcrit[n][k]);
    printf("\n");
  }
  if (failf) fclose(failf);
  return 0;
}

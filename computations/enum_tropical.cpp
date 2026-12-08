// enum_tropical.cpp -- the tropical (fibre-power) form of Frankl, notes section 13, on every lattice with |L| <= NMAX.
// For each non-atomistic L: top family A (closed sets with largest fibre), whether L^{x t} fails Frankl for all
// large t (lexicographic level test) or for some t <= 8 (direct), and diagnostics. Enumerator = enum_lattices.cpp.
// es_i = 2 #{closed C ∋ i} - |C| (skeleton = Max-J closure lattice), el_i = 2|up m_i| - n, d_i = el_i - es_i.
// Columns: skeleton Frankl failures, H_point, H_lambda, H_weak failures | LC_W, LC_min, sum_i d_i > 0.
// Build: g++ -O2 -std=c++17 -DWORDSIZE=32 -DMAXN=WORDSIZE enum_tropical.cpp -I/usr/include/x86_64-linux-gnu -lnautyW1 -o enum_tropical
// Usage: ./enum_tropical NMAX dumpfile [SPLIT PART NPARTS]
// enum_lattices.cpp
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
#include <cmath>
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



// ---- tropical scan (notes 13.4) ----
static long long tested[MAXN+1];
static long long nonatom[MAXN+1], evfail[MAXN+1], tfail[MAXN+1][9], emptyNotTop[MAXN+1], unifTrop[MAXN+1];
static long long v1f[MAXN+1], v2f[MAXN+1], v3f[MAXN+1], v3af[MAXN+1], v3mf[MAXN+1];
static long long tropTie[MAXN+1], h1p[MAXN+1], h1pp[MAXN+1], entSingle[MAXN+1]; static int maxJ0ent[MAXN+1];
static double bestMinFrac[MAXN+1], bestRatio[MAXN+1];
static int dumped = 0;
static void evaluate(const Lat &L) {
  int n = L.n; cnt[n]++;
  if (n < 3) return;
  mask Jm = 0; for (int x = 0; x < n; x++) if (isJI(L, x)) Jm |= 1u << x;
  std::vector<int> MJ; for (mask t = Jm; t; t &= t - 1) { int u = __builtin_ctz(t); if ((L.up[u] & Jm) == (1u << u)) MJ.push_back(u); }
  int k = MJ.size(); if (k < 2) return;
  tested[n]++;
  std::vector<unsigned> Bs(n);
  for (int a = 0; a < n; a++) { unsigned B = 0; for (int i = 0; i < k; i++) if (L.up[MJ[i]] >> a & 1) B |= 1u << i; Bs[a] = B; }
  std::vector<unsigned> S = Bs; std::sort(S.begin(), S.end());
  std::vector<std::pair<unsigned,int>> fib;               // (closed set, fibre size)
  for (size_t a = 0; a < S.size();) { size_t b = a; while (b < S.size() && S[b] == S[a]) b++; fib.push_back({S[a], (int)(b - a)}); a = b; }
  int Nmax = 0; for (auto &f : fib) Nmax = std::max(Nmax, f.second);
  if (Nmax == 1) return;                                   // atomistic: L is its own skeleton
  nonatom[n]++;
  int Nempty = 0; for (auto &f : fib) if (f.first == 0) Nempty = f.second;
  if (Nempty < Nmax) { int na = 0, sz1 = 1; for (auto &f : fib) if (f.second == Nmax) { na++; if (pc(f.first) != 1) sz1 = 0; }
    if (na == 1 && sz1) entSingle[n]++; maxJ0ent[n] = std::max(maxJ0ent[n], pc(Jm) - k);
    emptyNotTop[n]++; if (failf && emptyNotTop[n] <= 3) printLat(failf, L, "EMPTY_NOT_TOP"); }
  bestRatio[n] = std::max(bestRatio[n], (double)Nmax / Nempty);
  // top family
  int A = 0; std::vector<int> Ai(k, 0); long long wA = 0;
  for (auto &f : fib) if (f.second == Nmax) { A++; for (int i = 0; i < k; i++) Ai[i] += f.first >> i & 1; wA += 2 * pc(f.first) - k; }
  double mf = 1.0; for (int i = 0; i < k; i++) mf = std::min(mf, (double)Ai[i] / A);
  bestMinFrac[n] = std::max(bestMinFrac[n], mf);
  if (wA > 0) { unifTrop[n]++; if (failf && unifTrop[n] <= 5) printLat(failf, L, "UNIF_TROP_POS"); }
  bool tie = true; for (int i = 0; i < k; i++) if (2 * Ai[i] < A) tie = false;
  if (tie) { tropTie[n]++; if (failf && tropTie[n] <= 3) printLat(failf, L, "TOP_FAMILY_NO_STRICT_WITNESS"); }
  // eventual failure of the fibre powers L^{x t}: lexicographic sign by levels
  std::vector<int> vals; for (auto &f : fib) vals.push_back(f.second);
  std::sort(vals.rbegin(), vals.rend()); vals.erase(std::unique(vals.begin(), vals.end()), vals.end());
  bool allpos = true;
  for (int i = 0; i < k && allpos; i++) {
    int sgn = 0;
    for (int v : vals) { long long s = 0; for (auto &f : fib) if (f.second == v) s += (f.first >> i & 1) ? 1 : -1; if (s) { sgn = s > 0 ? 1 : -1; break; } }
    if (sgn <= 0) allpos = false;
  }
  // H1' : for every j in J0 and every l with j <= m_l, every Z containing l has N(Z) < Nmax
  { unsigned cov = 0;   // labels l lying below... i.e. with some j in J0 under m_l
    for (int i = 0; i < k; i++) if (L.down[MJ[i]] & Jm & ~(1u << MJ[i])) cov |= 1u << i;
    unsigned hit = 0; for (auto &f : fib) if (f.second == Nmax) hit |= f.first;
    if (cov & hit) { h1p[n]++; if (failf && h1p[n] <= 5) printLat(failf, L, "H1PRIME_FAIL"); }
    if ((cov & ~hit) == 0) { h1pp[n]++; if (failf && h1pp[n] <= 5) printLat(failf, L, "H1PP_FAIL"); }
  }
  // induction variants: T_u = {i : u <= m_i} for u in J0
  { unsigned hit = 0; for (auto &f : fib) if (f.second == Nmax) hit |= f.first;
    bool v1 = true, v2 = true, v3 = false, v3a = false, v3m = false;
    for (mask t = Jm; t; t &= t - 1) { int u = __builtin_ctz(t); bool isM = false; for (int i = 0; i < k; i++) if (MJ[i] == u) isM = true; if (isM) continue;
      unsigned Tu = 0; for (int i = 0; i < k; i++) if (L.down[MJ[i]] >> u & 1) Tu |= 1u << i;
      bool atom = pc(L.down[u]) == 2;
      if ((Tu & ~hit) == 0) { v1 = false; if (atom) v2 = false; }
      if ((Tu & hit) == 0) { v3 = true; if (atom) v3a = true;
        bool maxJ0 = true; for (mask t2 = Jm; t2; t2 &= t2 - 1) { int w = __builtin_ctz(t2); if (w == u) continue; bool wM = false; for (int i = 0; i < k; i++) if (MJ[i] == w) wM = true; if (!wM && (L.up[u] >> w & 1)) maxJ0 = false; }
        if (maxJ0) v3m = true; } }
    if (!v3a) { v3af[n]++; if (failf && v3af[n] <= 3) printLat(failf, L, "V3A_FAIL"); }
    if (!v3m) { v3mf[n]++; if (failf && v3mf[n] <= 3) printLat(failf, L, "V3M_FAIL"); }
    if (!v1) { v1f[n]++; if (failf && v1f[n] <= 3) printLat(failf, L, "V1_FAIL"); }
    if (!v2) { v2f[n]++; if (failf && v2f[n] <= 3) printLat(failf, L, "V2_FAIL"); }
    if (!v3) { v3f[n]++; if (failf && v3f[n] <= 3) printLat(failf, L, "V3_FAIL"); }
  }
  if (allpos) { evfail[n]++; if (failf) printLat(failf, L, "EVENTUAL_FAIL"); }
  // direct: ex_i(N^t) > 0 for all i, t = 1..8
  for (int t = 1; t <= 8; t++) {
    bool all = true;
    for (int i = 0; i < k && all; i++) { long long e = 0; for (auto &f : fib) { long long p = 1; for (int s = 0; s < t; s++) p *= f.second; e += (f.first >> i & 1) ? p : -p; } if (e <= 0) all = false; }
    if (all) { tfail[n][t]++; if (failf) printLat(failf, L, "POWER_FAIL"); }
  }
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
  for (int i = 0; i <= MAXN; i++) { mk3maxSlack[i] = -1000000; }
  failf = fopen(ff, "w");
  nopts.getcanon = TRUE;
  Lat one;
  one.n = 1; one.up[0] = 1; one.down[0] = 1;
  dfs(one);
  printf("# n lattices tested nonatomistic eventual_fail power_fail(t=1..8) | emptyNotTop maxRatio(Nmax/Nempty) | topFamilyNoStrictWitness bestMinFrac unifTropPositive | H1prime_fail H1pp_fail | emptyNotTop_with_single_point_top maxJ0_there | V1 V2 V3 fail | V3atom V3maxJ0 fail\n");
  for (int n = 3; n <= NMAX; n++) { if (SPLIT && n < SPLIT) continue;
    long long pf = 0; for (int t = 1; t <= 8; t++) pf += tfail[n][t];
    printf("%2d %10lld %10lld %10lld %lld %lld | %lld %.4f | %lld %.4f %lld | %lld %lld | %lld %d | %lld %lld %lld | %lld %lld\n", n, cnt[n], tested[n], nonatom[n], evfail[n], pf, emptyNotTop[n], bestRatio[n], tropTie[n], bestMinFrac[n], unifTrop[n], h1p[n], h1pp[n], entSingle[n], maxJ0ent[n], v1f[n], v2f[n], v3f[n], v3af[n], v3mf[n]); }
  if (failf) fclose(failf);
  return 0;
}

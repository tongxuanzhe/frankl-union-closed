// enum_lift.cpp -- tests the lift hypotheses of notes section 11 on every lattice with |L| <= NMAX.
// es_i = 2 #{closed C ∋ i} - |C| (skeleton = Max-J closure lattice), el_i = 2|up m_i| - n, d_i = el_i - es_i.
// Columns: skeleton Frankl failures, H_point, H_lambda, H_weak failures | LC_W, LC_min, sum_i d_i > 0.
// Build: g++ -O2 -std=c++17 -DWORDSIZE=32 -DMAXN=WORDSIZE enum_lift.cpp -I/usr/include/x86_64-linux-gnu -lnautyW1 -o enum_lift
// Usage: ./enum_lift NMAX dumpfile [SPLIT PART NPARTS]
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


static long long avgFail[MAXN+1], perbFail[MAXN+1], tested[MAXN+1];
static int worstPerb[MAXN+1], worstAvg[MAXN+1];
static inline int joinOf(const Lat &L, mask S, int bot) {
  if (!S) return bot;
  mask M = (L.n == 32) ? ~0u : ((1u << L.n) - 1);
  for (mask t = S; t; t &= t - 1) M &= L.up[__builtin_ctz(t)];
  for (mask t = M; t; t &= t - 1) { int z = __builtin_ctz(t); if (L.up[z] == M) return z; }
  return -1;
}

static long double maxWim[MAXN+1];
static long long gmfail[MAXN+1], r3any[MAXN+1], r3all[MAXN+1], wfail[MAXN+1], wimfail[MAXN+1], nocoll[MAXN+1];
static long long bl[MAXN+1], blim[MAXN+1], bsum[MAXN+1], idfail[MAXN+1];
static long long lw[MAXN+1], lm[MAXN+1], la[MAXN+1], hp[MAXN+1], hl[MAXN+1], hw[MAXN+1], skf[MAXN+1];
static bool feasible2(const std::vector<long long>& u, const std::vector<long long>& v) {
  // exists lambda in simplex with lambda.u <= 0 and lambda.v <= 0 ? (support <= 2 suffices)
  int k = u.size();
  for (int i = 0; i < k; i++) if (u[i] <= 0 && v[i] <= 0) return true;
  for (int i = 0; i < k; i++) for (int j = i + 1; j < k; j++) {
    // t in [0,1]: t*u_i + (1-t)*u_j <= 0 and t*v_i + (1-t)*v_j <= 0 ; each is an interval of t
    long double lo = 0, hi = 1;
    auto cut = [&](long double a, long double b) { // a*t + b*(1-t) <= 0  <=> (a-b) t <= -b
      long double c = a - b;
      if (c == 0) { if (b > 0) hi = -1; return; }
      long double t = -b / c;
      if (c > 0) hi = std::min(hi, t); else lo = std::max(lo, t);
    };
    cut(u[i], u[j]); cut(v[i], v[j]);
    if (lo <= hi + 1e-15) return true;
  }
  return false;
}
static void evaluate(const Lat &L) {
  int n = L.n; cnt[n]++;
  if (n < 3) return;
  mask Jm = 0; for (int x = 0; x < n; x++) if (isJI(L, x)) Jm |= 1u << x;
  std::vector<int> MJ; for (mask t = Jm; t; t &= t - 1) { int u = __builtin_ctz(t); if ((L.up[u] & Jm) == (1u << u)) MJ.push_back(u); }
  int k = MJ.size(); if (k < 2) return;
  tested[n]++;
  std::vector<unsigned> Bs; Bs.reserve(n);
  for (int a = 0; a < n; a++) { unsigned B = 0; for (int i = 0; i < k; i++) if (L.up[MJ[i]] >> a & 1) B |= 1u << i; Bs.push_back(B); }
  std::sort(Bs.begin(), Bs.end()); Bs.erase(std::unique(Bs.begin(), Bs.end()), Bs.end());
  long long ns = Bs.size();
  std::vector<long long> es(k), el(k), d(k);
  for (int i = 0; i < k; i++) {
    long long c = 0; for (unsigned B : Bs) c += B >> i & 1;
    es[i] = 2 * c - ns; el[i] = 2 * pc(L.up[MJ[i]]) - n; d[i] = el[i] - es[i];
  }
  bool skFr = false; for (int i = 0; i < k; i++) if (es[i] <= 0) skFr = true;
  if (!skFr) skf[n]++;
  bool p = false; for (int i = 0; i < k; i++) if (es[i] <= 0 && d[i] <= 0) p = true;
  if (!p) { hp[n]++; if (failf && hp[n] <= 3) printLat(failf, L, "HPOINT_FAIL"); }
  if (!feasible2(es, d)) { hl[n]++; if (failf && hl[n] <= 5) printLat(failf, L, "HLAMBDA_FAIL"); }
  { long long sw = 0, sm = 0; long long mn = 1LL << 60; for (int i = 0; i < k; i++) mn = std::min(mn, es[i]);
    for (int i = 0; i < k; i++) { if (es[i] <= 0) sw += d[i]; if (es[i] == mn) sm += d[i]; }
    if (sw > 0) { lw[n]++; if (failf && lw[n] <= 5) printLat(failf, L, "LCW_FAIL"); }
    if (sm > 0) { lm[n]++; if (failf && lm[n] <= 5) printLat(failf, L, "LCMIN_FAIL"); }
    long long sa = 0; for (int i = 0; i < k; i++) sa += d[i]; if (sa > 0) la[n]++; }
  if (!feasible2(es, el)) { hw[n]++; if (failf && hw[n] <= 5) printLat(failf, L, "HWEAK_FAIL"); }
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
  for (int i = 0; i <= MAXN; i++) { mk3maxSlack[i] = -1000000; worstPerb[i] = worstAvg[i] = -1000000; }
  failf = fopen(ff, "w");
  nopts.getcanon = TRUE;
  Lat one;
  one.n = 1; one.up[0] = 1; one.down[0] = 1;
  dfs(one);
  printf("# n lattices tested skeletonFrankl_fail Hpoint_fail Hlambda_fail Hweak_fail | LCW_fail LCmin_fail sum_d>0\n");
  for (int n = 3; n <= NMAX; n++) { if (SPLIT && n < SPLIT) continue; printf("%2d %12lld %12lld %6lld %8lld %8lld %8lld\n", n, cnt[n], tested[n], skf[n], hp[n], hl[n], hw[n]); printf("      | %lld %lld %lld\n", lw[n], lm[n], la[n]); }
  if (failf) fclose(failf);
  return 0;
}

#include <map>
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
static long long rMinT[MAXN+1], rSomeMinT[MAXN+1], rMaxH[MAXN+1], rAll[MAXN+1], multiU[MAXN+1];
static long long piU[MAXN+1], piJ[MAXN+1], piS[MAXN+1]; static double worstPi[MAXN+1];
static long long p1U[MAXN+1], p1J[MAXN+1], p1e[MAXN+1];
static long long sEa[MAXN+1], sEb[MAXN+1], sMa[MAXN+1], sMb[MAXN+1]; static double worstS[MAXN+1];
static int joinOf(const Lat &L, mask S, int bot) { if (!S) return bot; mask M = (L.n == 32) ? ~0u : ((1u << L.n) - 1); for (mask t = S; t; t &= t - 1) M &= L.up[__builtin_ctz(t)]; for (mask t = M; t; t &= t - 1) { int z = __builtin_ctz(t); if (L.up[z] == M) return z; } return -1; }
static int joinOfMask(const Lat &L, unsigned Z, const std::vector<int> &MJ) { mask M = (L.n == 32) ? ~0u : ((1u << L.n) - 1); for (size_t i = 0; i < MJ.size(); i++) if (Z >> i & 1) M &= L.up[MJ[i]]; for (mask t = M; t; t &= t - 1) { int z = __builtin_ctz(t); if (L.up[z] == M) return z; } return -1; }
static long long nhit2[MAXN+1], nhitAll[MAXN+1], k1a[MAXN+1], k1b[MAXN+1], coresChecked[MAXN+1], coreProper[MAXN+1]; static long long notLSM[MAXN+1], notTSM[MAXN+1], notIC[MAXN+1], noLeast[MAXN+1], multiStable[MAXN+1];
static int nhitMax[MAXN+1], sFailMax[MAXN+1], wHitMax[MAXN+1]; static long long sFail2[MAXN+1], wHit2[MAXN+1], pairGt1[MAXN+1]; static double pairMax[MAXN+1];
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
    // half-statements: exists u in Max(J0) with 2 N(Z) <= N(empty) [S_empty] or 2 N(Z) <= Nmax [S_max]
    //   for every Z with u <= m_Z (version a) / with Z meeting T_u (version b)
    { bool sea = false, seb = false, sma = false, smb = false; double worst = 1e9;
      for (mask t = Jm; t; t &= t - 1) { int u = __builtin_ctz(t); bool isM = false; for (int i = 0; i < k; i++) if (MJ[i] == u) isM = true; if (isM) continue;
        bool mx = true; for (mask t2 = Jm; t2; t2 &= t2 - 1) { int w = __builtin_ctz(t2); if (w == u) continue; bool wM = false; for (int i = 0; i < k; i++) if (MJ[i] == w) wM = true; if (!wM && (L.up[u] >> w & 1)) mx = false; }
        if (!mx) continue;
        unsigned Tu = 0; for (int i = 0; i < k; i++) if (L.down[MJ[i]] >> u & 1) Tu |= 1u << i;
        int ma = 0, mb = 0;
        for (auto &f : fib) { if (f.first == (unsigned)((1u << k) - 1)) continue;
          int mz = joinOfMask(L, f.first, MJ); bool ule = L.up[u] >> mz & 1;
          if (ule) ma = std::max(ma, f.second); if (f.first & Tu) mb = std::max(mb, f.second); }
        if (2 * ma <= Nempty) sea = true; if (2 * mb <= Nempty) seb = true; if (2 * ma <= Nmax) sma = true; if (2 * mb <= Nmax) smb = true;
        worst = std::min(worst, (double)ma / Nempty); }
      if (!sea) { sEa[n]++; if (failf && sEa[n] <= 3) printLat(failf, L, "SEMPTY_A_FAIL"); }
      if (!seb) sEb[n]++; if (!sma) sMa[n]++; if (!smb) sMb[n]++;
      worstS[n] = std::max(worstS[n], worst); }
#ifdef EXTRA
    // P1: N(Z) <= |F_empty n up u| for all Z with u <= m_Z.  p1U: for all u in Max(J0); p1J: for all u in J0; p1e: exists u in Max(J0)
    { bool allU = true, allJ = true, ex = false; unsigned Fe = 0; for (int a = 0; a < n; a++) if (Bs[a] == 0) Fe |= 1u << a;
      for (mask t = Jm; t; t &= t - 1) { int u = __builtin_ctz(t); bool isM = false; for (int i = 0; i < k; i++) if (MJ[i] == u) isM = true; if (isM) continue;
        bool mx = true; for (mask t2 = Jm; t2; t2 &= t2 - 1) { int w = __builtin_ctz(t2); if (w == u) continue; bool wM = false; for (int i = 0; i < k; i++) if (MJ[i] == w) wM = true; if (!wM && (L.up[u] >> w & 1)) mx = false; }
        int cap = pc(Fe & L.up[u]); bool ok = true;
        for (auto &f : fib) { int mz = joinOfMask(L, f.first, MJ); if ((L.up[u] >> mz & 1) && f.second > cap) ok = false; }
        if (!ok) { allJ = false; if (mx) allU = false; } else if (mx) ex = true; }
      if (!allU) { p1U[n]++; if (failf && p1U[n] <= 3) printLat(failf, L, "P1ALLU_FAIL"); }
      if (!allJ) p1J[n]++; if (!ex) { p1e[n]++; if (failf && p1e[n] <= 3) printLat(failf, L, "P1EX_FAIL"); } }
    // Pi: for v in J0, pi_v(Z) = #{x in F_Z : x != x^-}, x^- = join of (J \ v) below x.  Test 2 pi_v(Z) <= pi_v(empty) for Z != empty, [k]
    { bool allU = true, allJ = true, someU = false; double worst = 0;
      for (mask t = Jm; t; t &= t - 1) { int v = __builtin_ctz(t); bool isM = false; for (int i = 0; i < k; i++) if (MJ[i] == v) isM = true; if (isM) continue;
        bool mx = true; for (mask t2 = Jm; t2; t2 &= t2 - 1) { int w = __builtin_ctz(t2); if (w == v) continue; bool wM = false; for (int i = 0; i < k; i++) if (MJ[i] == w) wM = true; if (!wM && (L.up[v] >> w & 1)) mx = false; }
        std::vector<int> piZ(1u << k, 0);
        for (int a = 0; a < n; a++) { mask S = L.down[a] & Jm & ~(1u << v); int bot = -1; for (int z = 0; z < n; z++) if (pc(L.down[z]) == 1) bot = z;
          int am = S ? joinOf(L, S, bot) : bot; if (am != a) piZ[Bs[a]]++; }
        bool ok = true; for (unsigned Z = 1; Z + 1 < (1u << k); Z++) { if (2 * piZ[Z] > piZ[0]) ok = false; if (piZ[0]) worst = std::max(worst, (double)piZ[Z] / piZ[0]); }
        if (!ok) { allJ = false; if (mx) allU = false; } else if (mx) someU = true; }
      if (!allU) { piU[n]++; if (failf && piU[n] <= 3) printLat(failf, L, "PIALLU_FAIL"); }
      if (!allJ) piJ[n]++; if (!someU) piS[n]++; worstPi[n] = std::max(worstPi[n], worst); }
    // which u satisfy S (2 N(Z) <= N(empty) for all Z != [k] with u <= m_Z)?  selection rules among u in Max(J0)
    { std::vector<int> Uv, Tsz, ht; std::vector<bool> ok;
      for (mask t = Jm; t; t &= t - 1) { int u = __builtin_ctz(t); bool isM = false; for (int i = 0; i < k; i++) if (MJ[i] == u) isM = true; if (isM) continue;
        bool mx = true; for (mask t2 = Jm; t2; t2 &= t2 - 1) { int w = __builtin_ctz(t2); if (w == u) continue; bool wM = false; for (int i = 0; i < k; i++) if (MJ[i] == w) wM = true; if (!wM && (L.up[u] >> w & 1)) mx = false; }
        if (!mx) continue;
        unsigned Tu = 0; for (int i = 0; i < k; i++) if (L.down[MJ[i]] >> u & 1) Tu |= 1u << i;
        bool g = true; for (auto &f : fib) { if (f.first == (unsigned)((1u << k) - 1)) continue; int mz = joinOfMask(L, f.first, MJ); if ((L.up[u] >> mz & 1) && 2 * f.second > Nempty) g = false; }
        Uv.push_back(u); Tsz.push_back(pc(Tu)); ht.push_back(pc(L.down[u] & Jm)); ok.push_back(g); }
      int mT = 99, mH = -1; for (size_t a = 0; a < Uv.size(); a++) { mT = std::min(mT, Tsz[a]); mH = std::max(mH, ht[a]); }
      bool allMinT = true, someMinT = false, allMaxH = true, all = true;
      for (size_t a = 0; a < Uv.size(); a++) { if (Tsz[a] == mT) { if (ok[a]) someMinT = true; else allMinT = false; } if (ht[a] == mH && !ok[a]) allMaxH = false; if (!ok[a]) all = false; }
      if (!allMinT) rMinT[n]++; if (!someMinT) rSomeMinT[n]++; if (!allMaxH) rMaxH[n]++; if (!all) rAll[n]++;
      if (Uv.size() >= 2) multiU[n]++; }
#endif

    // cores (notes 13.9): for a top member Z, iterate Y <- cl( U_{x in F_Z} B(m_Y v gamma(x)) ) from Y = empty,
    // gamma(x) = join of J0 below x. Check (K1a) every m_Y v gamma(x) lies in F_Y, (K1b) J0 below m_Z lies below m_Y.
    // nhit = #{u in Max(J0) : T_u meets the top family}; record its maximum and lattices with nhit >= 2.
    { unsigned hit = 0; for (auto &f : fib) if (f.second == Nmax) hit |= f.first;
      mask J0m = Jm; for (int i = 0; i < k; i++) J0m &= ~(1u << MJ[i]);
      int bot = -1; for (int z = 0; z < n; z++) if (pc(L.down[z]) == 1) bot = z;
      int nh = 0, nu = 0; std::vector<unsigned> stableD;
      for (mask t = J0m; t; t &= t - 1) { int u = __builtin_ctz(t); if (L.up[u] & J0m & ~(1u << u)) continue; nu++;
        unsigned Tu = 0; for (int i = 0; i < k; i++) if (L.down[MJ[i]] >> u & 1) Tu |= 1u << i;
        if (Tu & hit) nh++; }

      // sFailCnt: #{u in Max(J0) failing S (some Z != [k], u <= m_Z, 2 N(Z) > N(empty))}; wHitCnt: #{u : some Z != [k], u <= m_Z, N(Z) >= N(empty)}
      { int sf = 0, wh = 0; std::vector<int> muv;
        for (mask t = J0m; t; t &= t - 1) { int u = __builtin_ctz(t); if (L.up[u] & J0m & ~(1u << u)) continue;
          bool bs = false, bw = false;
          for (auto &f : fib) { if (f.first == (unsigned)((1u << k) - 1)) continue; int mz = joinOfMask(L, f.first, MJ);
            if (L.up[u] >> mz & 1) { if (2 * f.second > Nempty) bs = true; if (f.second >= Nempty) bw = true; } }
          sf += bs; wh += bw;
          int mu = 0; for (auto &f : fib) { if (f.first == (unsigned)((1u << k) - 1)) continue; int mz = joinOfMask(L, f.first, MJ); if (L.up[u] >> mz & 1) mu = std::max(mu, f.second); }
          muv.push_back(mu); }
        std::sort(muv.rbegin(), muv.rend());
        if (muv.size() >= 2) { double r = (double)(muv[0] + muv[1]) / Nempty; if (r > pairMax[n]) { pairMax[n] = r; if (failf && r > 1) printLat(failf, L, "PAIR_GT1"); } if (muv[0] + muv[1] > Nempty) pairGt1[n]++; }
        sFailMax[n] = std::max(sFailMax[n], sf); if (sf >= 2) { sFail2[n]++; if (failf && sFail2[n] <= 3) printLat(failf, L, "SFAIL2"); }
        wHitMax[n] = std::max(wHitMax[n], wh); if (wh >= 2) { wHit2[n]++; if (failf && wHit2[n] <= 3) printLat(failf, L, "WHIT2"); } }
      nhitMax[n] = std::max(nhitMax[n], nh); if (nh >= 2) { nhit2[n]++; if (failf && nhit2[n] <= 5) printLat(failf, L, "NHIT2"); }
      if (nh == nu) nhitAll[n]++;
      for (auto &f : fib) { if (f.second != Nmax) continue; unsigned Z = f.first; unsigned Y = 0;
        for (int it = 0; it < 40; it++) { int mY = joinOfMask(L, Y, MJ); unsigned Sx = 0;
          for (int a = 0; a < n; a++) if (Bs[a] == Z) { int g = joinOf(L, L.down[a] & J0m, bot); Sx |= Bs[joinOf(L, (1u << mY) | (1u << g), bot)]; }
          unsigned Y2 = Sx ? Bs[joinOfMask(L, Sx, MJ)] : 0; if (Y2 == Y) break; Y = Y2; }
        int mY = joinOfMask(L, Y, MJ), mZ = joinOfMask(L, Z, MJ);
        for (int a = 0; a < n; a++) if (Bs[a] == Z) { int g = joinOf(L, L.down[a] & J0m, bot); if (Bs[joinOf(L, (1u << mY) | (1u << g), bot)] != Y) k1a[n]++; }
        if (L.down[mZ] & J0m & ~L.down[mY]) { k1b[n]++; if (failf && k1b[n] <= 3) printLat(failf, L, "K1B_FAIL"); }
        coresChecked[n]++; if (Y != Z) coreProper[n]++;
        if (Y == Z && (L.down[mZ] & J0m)) { stableD.push_back(Z); } }
      // A intersection-closed? least element?
      { std::vector<unsigned> Av; for (auto &f : fib) if (f.second == Nmax) Av.push_back(f.first);
        bool ic = true; unsigned all = ~0u; for (unsigned X : Av) { all &= X; for (unsigned Y2 : Av) { bool in = false; for (unsigned W : Av) if (W == (X & Y2)) in = true; if (!in) ic = false; } }
        // log-supermodularity N(Z n Z') N(cl(Z u Z')) >= N(Z) N(Z') on the closure lattice
        { std::map<unsigned,int> Nf; for (auto &f : fib) Nf[f.first] = f.second; bool lsm = true, tsm = true;
          for (auto &f : fib) for (auto &g : fib) { unsigned I = f.first & g.first; unsigned Uc = Bs[joinOfMask(L, f.first | g.first, MJ)];
            if ((long long)Nf[I] * Nf[Uc] < (long long)f.second * g.second) lsm = false;
            if (std::max(Nf[I], Nf[Uc]) < std::min(f.second, g.second)) tsm = false; }
          if (!lsm) notLSM[n]++; if (!tsm) notTSM[n]++; }
        bool least = false; for (unsigned W : Av) if (W == all) least = true;
        if (!ic) notIC[n]++; if (!least) noLeast[n]++;
        if (stableD.size() >= 2) { multiStable[n]++; if (failf && multiStable[n] <= 3) printLat(failf, L, "MULTI_STABLE_D"); } }
      }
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
  printf("# n lattices tested nonatomistic eventual_fail power_fail(t=1..8) | emptyNotTop maxRatio(Nmax/Nempty) | topFamilyNoStrictWitness bestMinFrac unifTropPositive | H1prime_fail H1pp_fail | emptyNotTop_with_single_point_top maxJ0_there | V1 V2 V3 fail | V3atom V3maxJ0 fail | S_empty(a,b) S_max(a,b) fail, worst min_u max N(Z)/N(empty) | P1 allMaxJ0 allJ0 exists fail | Pi allMaxJ0 allJ0 someMaxJ0 fail worstratio | S-rules: allMinT someMinT allMaxHeight allU fail, lattices with |MaxJ0|>=2 (P1, Pi, S-rules only with -DEXTRA) | max nhit, nhit>=2, nhit=|MaxJ0| | cores checked, proper, K1a K1b violations | max #u failing S, lattices with >=2; max #u weakly hit (N(Z) >= N(empty)), lattices with >=2 | max over a != b in Max(J0) of (M_a + M_b)/N(empty), M_u = max N(Z) over Z != [k] with u <= m_Z; lattices with ratio > 1\n");
  for (int n = 3; n <= NMAX; n++) { if (SPLIT && n < SPLIT) continue;
    long long pf = 0; for (int t = 1; t <= 8; t++) pf += tfail[n][t];
    printf("%2d %10lld %10lld %10lld %lld %lld | %lld %.4f | %lld %.4f %lld | %lld %lld | %lld %d | %lld %lld %lld | %lld %lld | %lld %lld %lld %lld %.4f | %lld %lld %lld | %lld %lld %lld %.4f | %lld %lld %lld %lld %lld\n", n, cnt[n], tested[n], nonatom[n], evfail[n], pf, emptyNotTop[n], bestRatio[n], tropTie[n], bestMinFrac[n], unifTrop[n], h1p[n], h1pp[n], entSingle[n], maxJ0ent[n], v1f[n], v2f[n], v3f[n], v3af[n], v3mf[n], sEa[n], sEb[n], sMa[n], sMb[n], worstS[n], p1U[n], p1J[n], p1e[n], piU[n], piJ[n], piS[n], worstPi[n], rMinT[n], rSomeMinT[n], rMaxH[n], rAll[n], multiU[n]);
    printf("   | %d %lld %lld | %lld %lld %lld %lld | %d %lld %d %lld", nhitMax[n], nhit2[n], nhitAll[n], coresChecked[n], coreProper[n], k1a[n], k1b[n], sFailMax[n], sFail2[n], wHitMax[n], wHit2[n]);
    printf("   | %.4f %lld | A not int-closed %lld, no least %lld, >=2 core-stable tops with D != 0: %lld | not log-supermod %lld, max(N(meet),N(join)) < min %lld\n", pairMax[n], pairGt1[n], notIC[n], noLeast[n], multiStable[n], notLSM[n], notTSM[n]); }
  if (failf) fclose(failf);
  return 0;
}

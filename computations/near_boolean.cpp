// near_boolean.cpp
//
// Exhaustive local search around seed lattices (Boolean lattices etc.):
// generates, up to isomorphism, EVERY lattice reachable from a seed by at most
// D elementary moves, where a move is
//   (+) adding one join-irreducible element (all (p, U) of Prop. 2.7), or
//   (-) deleting one join-irreducible element (Prop. 2.4).
// Lattices up to 64 elements (uint64 masks). Isomorph rejection: nauty.
// Every lattice reached is checked for MK3 and MaxJ-MK3; lattices with
// MK3 slack >= -1 are printed.
//
// Build: g++ -O2 -std=c++17 -DWORDSIZE=64 -DMAXN=WORDSIZE near_boolean.cpp \
//            -I/usr/include/x86_64-linux-gnu -lnautyL1 -o near_boolean
// Usage: ./near_boolean SEED DEPTH      SEED in {B3,B4,B5,B3xC3,C3xB2xB?}

#include <nauty/nauty.h>
#include <nauty/nautinv.h>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <set>
#include <string>
#include <algorithm>
#include <functional>

typedef uint64_t mask;
static inline int pc(mask x) { return __builtin_popcountll(x); }
static inline int ctz(mask x) { return __builtin_ctzll(x); }
static inline mask B1(int i) { return (mask)1 << i; }

struct Lat {
  int n;
  std::vector<mask> up, down;
};

static void fixDown(Lat &L) {
  L.down.assign(L.n, 0);
  for (int x = 0; x < L.n; x++)
    for (mask t = L.up[x]; t; t &= t - 1) L.down[ctz(t)] |= B1(x);
}
static mask lowerCovers(const Lat &L, int x) {
  mask D = L.down[x] & ~B1(x), r = 0;
  for (mask t = D; t; t &= t - 1) { int y = ctz(t); if ((L.up[y] & D) == B1(y)) r |= B1(y); }
  return r;
}
static bool isJI(const Lat &L, int x) { return pc(L.down[x]) > 1 && pc(lowerCovers(L, x)) == 1; }

static DEFAULTOPTIONS_DIGRAPH(nopts);
static std::vector<mask> canon(const Lat &L) {
  int n = L.n, m = 1;
  graph g[MAXN], cg[MAXN];
  int lab[MAXN], ptn[MAXN], orbits[MAXN];
  statsblk stats;
  EMPTYGRAPH(g, m, n);
  for (int i = 0; i < n; i++)
    for (mask t = L.up[i] & ~B1(i); t; t &= t - 1) ADDONEARC(g, i, ctz(t), m);
  std::vector<std::pair<long long, int>> v(n);
  for (int i = 0; i < n; i++) v[i] = {(long long)pc(L.down[i]) * 128 + pc(L.up[i]), i};
  std::sort(v.begin(), v.end());
  for (int i = 0; i < n; i++) { lab[i] = v[i].second; ptn[i] = (i + 1 < n && v[i + 1].first == v[i].first); }
  nopts.getcanon = TRUE; nopts.defaultptn = FALSE;
  densenauty(g, lab, ptn, orbits, &nopts, &stats, m, n, cg);
  std::vector<mask> r(cg, cg + n);
  r.push_back(n);
  return r;
}

struct Eval { int slack, maxjslack, nJ; };
static Eval evaluate(const Lat &L) {
  int n = L.n;
  std::vector<int> J;
  mask Jm = 0;
  for (int x = 0; x < n; x++) if (isJI(L, x)) { J.push_back(x); Jm |= B1(x); }
  Eval e{-1000000, -1000000, (int)J.size()};
  std::vector<int> s, sm;
  for (int u : J) {
    s.push_back(pc(L.up[u]));
    if ((L.up[u] & Jm) == B1(u)) sm.push_back(pc(L.up[u]));
  }
  std::sort(s.begin(), s.end()); std::sort(sm.begin(), sm.end());
  if (s.size() >= 2) e.slack = s[0] + s[1] - n;
  if (sm.size() >= 2) e.maxjslack = sm[0] + sm[1] - n;
  return e;
}

static void children(const Lat &P, std::vector<Lat> &out) {
  int n = P.n;
  if (n >= 64) return;
  int top = -1;
  for (int i = 0; i < n; i++) if (pc(P.up[i]) == 1) top = i;
  mask all = (n == 64) ? ~(mask)0 : (B1(n) - 1);
  for (int p = 0; p < n; p++) {
    mask Q = P.up[p] & ~B1(p);
    std::vector<int> q;
    for (mask t = Q; t; t &= t - 1) q.push_back(ctz(t));
    mask notBelowP = all & ~P.down[p];
    std::function<void(size_t, mask, mask)> rec = [&](size_t i, mask anti, mask U) {
      if (i == q.size()) {
        if (U == 0 && p != top) return;
        for (mask t = notBelowP; t; t &= t - 1) {
          int x = ctz(t);
          mask M = U & P.up[x];
          if (!M) return;
          bool ok = false;
          for (mask s = M; s; s &= s - 1) if (P.up[ctz(s)] == M) { ok = true; break; }
          if (!ok) return;
        }
        Lat C; C.n = n + 1; C.up = P.up; C.up.push_back(U | B1(n));
        for (mask t = P.down[p]; t; t &= t - 1) C.up[ctz(t)] |= B1(n);
        fixDown(C);
        out.push_back(C);
        return;
      }
      int y = q[i];
      rec(i + 1, anti, U);
      if (!(P.up[y] & anti) && !(P.down[y] & anti)) rec(i + 1, anti | B1(y), U | P.up[y]);
    };
    rec(0, 0, 0);
  }
}

static void parents(const Lat &L, std::vector<Lat> &out) {
  int n = L.n;
  if (n <= 2) return;
  for (int u = 0; u < n; u++) {
    if (!isJI(L, u)) continue;
    // remove u, reindex
    Lat P; P.n = n - 1; P.up.resize(n - 1);
    for (int x = 0, k = 0; x < n; x++) {
      if (x == u) continue;
      mask m = L.up[x] & ~B1(u);
      mask lo = m & (B1(u) - 1), hi = (m >> (u + 1)) << u;
      P.up[k++] = lo | hi;
    }
    fixDown(P);
    out.push_back(P);
  }
}

static Lat boolLat(int k) {
  Lat L; L.n = 1 << k; L.up.resize(L.n);
  for (int a = 0; a < L.n; a++) { mask m = 0; for (int b = 0; b < L.n; b++) if ((a & b) == a) m |= B1(b); L.up[a] = m; }
  fixDown(L); return L;
}
static Lat product(const Lat &A, const Lat &B) {
  Lat L; L.n = A.n * B.n; L.up.resize(L.n);
  for (int a = 0; a < A.n; a++) for (int b = 0; b < B.n; b++) {
    mask m = 0;
    for (mask s = A.up[a]; s; s &= s - 1) for (mask t = B.up[b]; t; t &= t - 1) m |= B1(ctz(s) * B.n + ctz(t));
    L.up[a * B.n + b] = m;
  }
  fixDown(L); return L;
}
static Lat chain(int k) { Lat L; L.n = k; L.up.resize(k); for (int i = 0; i < k; i++) L.up[i] = (B1(k) - 1) & ~(B1(i) - 1); fixDown(L); return L; }

static void printLat(const Lat &L, const char *tag, Eval e) {
  printf("%s n=%d |J|=%d slack=%d maxJslack=%d covers:", tag, L.n, e.nJ, e.slack, e.maxjslack);
  for (int x = 0; x < L.n; x++) {
    mask U = L.up[x] & ~B1(x);
    for (mask t = U; t; t &= t - 1) { int y = ctz(t); if ((L.down[y] & U) == B1(y)) printf(" %d<%d", x, y); }
  }
  printf("\n");
}

int main(int argc, char **argv) {
  std::string seed = argc > 1 ? argv[1] : "B4";
  int D = argc > 2 ? atoi(argv[2]) : 2;
  Lat S;
  if (seed == "B3") S = boolLat(3);
  else if (seed == "B4") S = boolLat(4);
  else if (seed == "B5") S = boolLat(5);
  else if (seed == "B3xC3") S = product(boolLat(3), chain(3));
  else if (seed == "B2xC3") S = product(boolLat(2), chain(3));
  else if (seed == "B4xC3") S = product(boolLat(4), chain(3));
  else { fprintf(stderr, "unknown seed\n"); return 1; }
  std::set<std::vector<mask>> seen;
  std::vector<Lat> frontier{S};
  seen.insert(canon(S));
  long long total = 1, fails = 0, mfails = 0, near = 0;
  int worstNonBool = -1000000;
  for (int d = 1; d <= D; d++) {
    std::vector<Lat> next;
    for (const Lat &L : frontier) {
      std::vector<Lat> nb;
      children(L, nb);
      parents(L, nb);
      for (Lat &C : nb) {
        auto c = canon(C);
        if (!seen.insert(c).second) continue;
        total++;
        Eval e = evaluate(C);
        bool isBool = (pc((mask)C.n) == 1) && e.nJ > 0 && (1 << e.nJ) == C.n;  // |L| = 2^|J| iff Boolean
        if (!isBool && e.slack > worstNonBool) worstNonBool = e.slack;
        if (e.slack > 0) { fails++; printLat(C, "MK3_FAIL", e); }
        if (e.nJ >= 2 && e.maxjslack > 0 && e.maxjslack > -1000000) { mfails++; printLat(C, "MAXJ_FAIL", e); }
        if (e.slack >= -1 && e.slack <= 0) { near++; if (C.n >= 15) printLat(C, isBool ? "BOOLEAN" : "NEAR", e); }
        next.push_back(C);
      }
    }
    printf("# depth %d: new lattices %zu (total %lld)\n", d, next.size(), total);
    fflush(stdout);
    frontier.swap(next);
  }
  printf("# seed %s depth %d: lattices %lld, MK3 failures %lld, MaxJ-MK3 failures %lld, slack in {-1,0}: %lld, max slack among non-Boolean: %d\n",
         seed.c_str(), D, total, fails, mfails, near, worstNonBool);
  return 0;
}

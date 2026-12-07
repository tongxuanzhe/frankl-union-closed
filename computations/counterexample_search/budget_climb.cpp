// Hill-climb over closure systems on k points given by implications P -> x (|P| >= 2 for atomistic,
// or any P when GEN=1).  Lattice = closed sets.  Max join-irreducibles of the lattice are computed
// generally.  Targets: R3 (some min-collapse max JI has 2|up| <= n) and W (sum ex_i/c_i <= 0).
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <random>
#include <algorithm>
using namespace std;
int K, GEN; mt19937_64 rng;
struct Imp { unsigned P; int x; };
static unsigned clos(unsigned S, const vector<Imp>& I) {
  bool ch = true;
  while (ch) { ch = false; for (auto& m : I) if ((m.P & S) == m.P && !(S >> m.x & 1)) { S |= 1u << m.x; ch = true; } }
  return S;
}
struct Res { int n; double W; int r3; bool valid; vector<int> ex, c; };
static Res eval(const vector<Imp>& I) {
  Res r; r.valid = false;
  unsigned FULL = (1u << K) - 1;
  vector<unsigned> F; vector<int> pos(1u << K, -1);
  for (unsigned S = 0; S <= FULL; S++) if (clos(S, I) == S) { pos[S] = F.size(); F.push_back(S); }
  int n = F.size(); r.n = n;
  // join-irreducibles: closed sets with one lower cover; equivalently cl{x} with cl{x} != join of smaller
  vector<unsigned> J;
  for (unsigned S : F) {
    if (!S) continue;
    vector<unsigned> b; for (unsigned T : F) if ((T & S) == T && T != S) b.push_back(T);
    int cov = 0; for (unsigned T : b) { bool mx = true; for (unsigned U : b) if (U != T && (U & T) == T) { mx = false; break; } cov += mx; }
    if (cov == 1) J.push_back(S);
  }
  vector<unsigned> MJ; for (unsigned x : J) { bool mx = true; for (unsigned y : J) if (y != x && (y & x) == x) mx = false; if (mx) MJ.push_back(x); }
  int k = MJ.size(); if (k < 2) return r;
  r.ex.resize(k); r.c.resize(k);
  for (int i = 0; i < k; i++) {
    unsigned m = MJ[i]; int up = 0, c = 0;
    for (unsigned A : F) if ((A & m) == m) {
      up++; unsigned U = 0; for (unsigned x : J) if ((x & m) != x && (x & A) == x) U |= x;
      if (clos(U, I) == A) c++;
    }
    r.ex[i] = 2 * up - n; r.c[i] = c;
  }
  int mc = *min_element(r.c.begin(), r.c.end());
  r.r3 = -1000000; for (int i = 0; i < k; i++) if (r.c[i] == mc) r.r3 = max(r.r3, -r.ex[i]) ; // r3 = max(-ex) over argmin c; failure iff r3 < 0
  r.r3 = -r.r3; // now r3 = min ex over argmin c ; R3 fails iff r3 > 0
  if (mc == 0) r.W = -1e9; else { r.W = 0; for (int i = 0; i < k; i++) r.W += (double)r.ex[i] / r.c[i]; }
  r.valid = true; return r;
}
static Imp rndImp() {
  Imp m; m.x = rng() % K;
  do { m.P = rng() & ((1u << K) - 1); m.P &= ~(1u << m.x); } while (!GEN && __builtin_popcount(m.P) < 2);
  return m;
}
int main(int argc, char** argv) {
  K = atoi(argv[1]); GEN = atoi(argv[2]); int seed = atoi(argv[3]); int restarts = atoi(argv[4]); int target = atoi(argv[5]); // 0: R3, 1: W
  rng.seed(seed);
  double best = -1e18;
  for (int rs = 0; rs < restarts; rs++) {
    vector<Imp> I; int m0 = 1 + rng() % 8; for (int j = 0; j < m0; j++) I.push_back(rndImp());
    Res cur = eval(I); double cs = !cur.valid ? -1e18 : (target ? cur.W : cur.r3 + 0.001 * cur.W);
    for (int it = 0; it < 1500; it++) {
      vector<Imp> H = I; double r = (rng() % 1000) / 1000.0;
      if (r < 0.35 && !H.empty()) H[rng() % H.size()] = rndImp();
      else if (r < 0.65 && H.size() < 40) H.push_back(rndImp());
      else if (r < 0.85 && H.size() > 1) H.erase(H.begin() + rng() % H.size());
      else if (!H.empty()) { auto& m = H[rng() % H.size()]; unsigned b = 1u << (rng() % K); if (!(b >> m.x & 1)) { m.P ^= b; if (!GEN && __builtin_popcount(m.P) < 2) m.P ^= b; } }
      Res R = eval(H); if (!R.valid) continue;
      double s = target ? R.W : R.r3 + 0.001 * R.W;
      if (s >= cs) { I = H; cs = s; cur = R; }
    }
    if (cs > best) {
      best = cs;
      printf("restart %d score %.4f n=%d ex:", rs, cs, cur.n); for (int e : cur.ex) printf(" %d", e); printf(" c:"); for (int c : cur.c) printf(" %d", c);
      printf(" imps:"); for (auto& m : I) printf(" %x>%d", m.P, m.x); printf("%s\n", (target ? cur.W > 1e-9 : cur.r3 > 0) ? "  <<< COUNTEREXAMPLE" : ""); fflush(stdout);
    }
  }
}

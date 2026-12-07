// Hill-climb on closure systems (Horn implications P -> x on E points) to break H_point:
// score = min over maximal JIs i with skeleton excess es_i <= 0 of d_i = ex_i(L) - es_i  (H_point fails iff > 0).
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <random>
#include <algorithm>
using namespace std;
int E, MODE; mt19937_64 rng;
struct Imp { unsigned P; int x; };
static unsigned clos(unsigned S, const vector<Imp>& I) { bool ch = true; while (ch) { ch = false; for (auto& m : I) if ((m.P & S) == m.P && !(S >> m.x & 1)) { S |= 1u << m.x; ch = true; } } return S; }
static double score(const vector<Imp>& I, int* nOut, vector<long long>* esO, vector<long long>* elO) {
  unsigned FULL = (1u << E) - 1; vector<unsigned> F;
  for (unsigned S = 0; S <= FULL; S++) if (clos(S, I) == S) F.push_back(S);
  int n = F.size(); *nOut = n;
  vector<unsigned> J;
  for (unsigned S : F) { if (!S) continue; vector<unsigned> b; for (unsigned T : F) if ((T & S) == T && T != S) b.push_back(T);
    int cov = 0; for (unsigned T : b) { bool mx = true; for (unsigned U : b) if (U != T && (U & T) == T) { mx = false; break; } cov += mx; } if (cov == 1) J.push_back(S); }
  vector<unsigned> MJ; for (unsigned x : J) { bool mx = true; for (unsigned y : J) if (y != x && (y & x) == x) mx = false; if (mx) MJ.push_back(x); }
  int k = MJ.size(); if (k < 2) return -1e9;
  vector<unsigned> Bs; for (unsigned A : F) { unsigned B = 0; for (int i = 0; i < k; i++) if ((A & MJ[i]) == MJ[i]) B |= 1u << i; Bs.push_back(B); }
  vector<unsigned> U = Bs; sort(U.begin(), U.end()); U.erase(unique(U.begin(), U.end()), U.end());
  long long ns = U.size(); vector<long long> es(k), el(k);
  for (int i = 0; i < k; i++) { long long c = 0, d = 0; for (unsigned B : U) c += B >> i & 1; for (unsigned B : Bs) d += B >> i & 1; es[i] = 2 * c - ns; el[i] = 2 * d - n; }
  *esO = es; *elO = el;
  double best = 0, all = 0; bool any = false;
  for (int i = 0; i < k; i++) { all += el[i] - es[i]; if (es[i] <= 0) { any = true; best += el[i] - es[i]; } }
  if (!any) return 1e8; // skeleton Frankl fails: would be a Frankl counterexample
  if (MODE) best = all;
  if ((double)(n - ns) / n < 0.2) return -1e6 + (double)(n - ns) / n;   // force genuinely non-atomistic lattices
  return best / n;   // normalised min d over skeleton witnesses; H_point fails iff > 0
}
static Imp rnd() { Imp m; m.x = rng() % E; do { m.P = rng() & ((1u << E) - 1); m.P &= ~(1u << m.x); } while (__builtin_popcount(m.P) > 4); return m; }
int main(int argc, char** argv) {
  E = atoi(argv[1]); rng.seed(atoi(argv[2])); int restarts = atoi(argv[3]); MODE = atoi(argv[4]); double best = -1e18;
  for (int rs = 0; rs < restarts; rs++) {
    vector<Imp> I; int m0 = 2 + rng() % 12; for (int j = 0; j < m0; j++) I.push_back(rnd());
    int n; vector<long long> es, el; double cs = score(I, &n, &es, &el);
    for (int it = 0; it < 800; it++) {
      vector<Imp> H = I; int r = rng() % 10;
      if (r < 4 && !H.empty()) H[rng() % H.size()] = rnd(); else if (r < 7 && H.size() < 40) H.push_back(rnd()); else if (H.size() > 1) H.erase(H.begin() + rng() % H.size());
      int n2; vector<long long> es2, el2; double s = score(H, &n2, &es2, &el2);
      if (s >= cs) { I = H; cs = s; n = n2; es = es2; el = el2; }
    }
    if (cs > best) { best = cs; printf("restart %d score %.3f n=%d es:", rs, cs, n); for (auto e : es) printf(" %lld", e); printf(" el:"); for (auto e : el) printf(" %lld", e);
      printf(" imps:"); for (auto& m : I) printf(" %x>%d", m.P, m.x); printf("%s\n", cs > 0 ? (MODE ? "  <<< SUM_D FAILS" : "  <<< LC_W FAILS") : ""); fflush(stdout); }
  }
}

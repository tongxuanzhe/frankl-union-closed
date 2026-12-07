// anneal_mk3.cpp
//
// Simulated-annealing search for counterexamples to MK3 among union-closed
// families on a small ground set [n] (n <= 12).
//
// Lattice form used (equivalent to the J-form on the dual lattice):
//   F  = union-closed family containing the empty set, ordered by inclusion;
//   M(F) = meet-irreducible members of F (exactly one upper cover in F);
//   Frankl : exists m in M(F) with |down m| <= |F|/2
//   MK3    : exist m1 != m2 in M(F) with |down m1| + |down m2| <= |F|
// (|down m_x| = number of members avoiding x, where m_x is the largest
//  member avoiding x; every meet-irreducible is some m_x.)
//
// The state is a list of generator sets; F is their union-closure plus {}.
// Score = (best MK3 pair sum - |F|) / |F|   (MK3 fails iff score > 0).
//
// Build: g++ -O2 -std=c++17 anneal_mk3.cpp -o anneal_mk3
// Usage: ./anneal_mk3 n seed iterations

#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <vector>
#include <algorithm>
#include <random>
#include <cmath>

static int N;
static std::mt19937_64 rng;

struct Eval {
  int size;
  int mk3slack;     // best pair sum - |F|   (fail iff > 0)
  int frankslack;   // 2*min|down m| - |F|  (fail iff > 0)
  int nmi;
};

static std::vector<uint32_t> closure(const std::vector<uint32_t> &gens) {
  static std::vector<char> in;
  in.assign(1u << N, 0);
  std::vector<uint32_t> F;
  F.push_back(0); in[0] = 1;
  for (uint32_t g : gens) {
    if (in[g]) continue;
    size_t cur = F.size();
    // add g and all unions of g with existing members
    for (size_t i = 0; i < cur; i++) {
      uint32_t s = F[i] | g;
      if (!in[s]) { in[s] = 1; F.push_back(s); }
    }
  }
  for (uint32_t s : F) in[s] = 0;
  return F;
}

static Eval evaluate(const std::vector<uint32_t> &F) {
  Eval e;
  e.size = (int)F.size();
  uint32_t top = 0;
  for (uint32_t s : F) top |= s;
  std::vector<int> downs;
  std::vector<uint32_t> mis;
  for (int x = 0; x < N; x++) {
    if (!(top >> x & 1)) continue;
    uint32_t mx = 0;
    for (uint32_t s : F) if (!(s >> x & 1)) mx |= s;
    // is mx meet-irreducible? minimal members strictly above mx
    std::vector<uint32_t> above;
    for (uint32_t s : F) if ((s & mx) == mx && s != mx) above.push_back(s);
    int nmin = 0;
    for (uint32_t s : above) {
      bool minimal = true;
      for (uint32_t t : above) if (t != s && (t & s) == t) { minimal = false; break; }
      if (minimal) nmin++;
      if (nmin > 1) break;
    }
    if (nmin != 1) continue;
    bool dup = false;
    for (uint32_t m : mis) if (m == mx) dup = true;
    if (dup) continue;
    mis.push_back(mx);
    int d = 0;
    for (uint32_t s : F) if ((s & mx) == s) d++;
    downs.push_back(d);
  }
  std::sort(downs.begin(), downs.end());
  e.nmi = (int)downs.size();
  if (downs.size() >= 2) e.mk3slack = downs[0] + downs[1] - e.size;
  else e.mk3slack = -1000000;
  e.frankslack = downs.empty() ? -1000000 : 2 * downs[0] - e.size;
  return e;
}

static double score(const Eval &e) {
  if (e.nmi < 2 || e.size < 4) return -10.0;
  return (double)e.mk3slack / e.size;
}

int main(int argc, char **argv) {
  if (argc < 4) { fprintf(stderr, "usage: %s n seed iters\n", argv[0]); return 1; }
  N = atoi(argv[1]);
  rng.seed(atoll(argv[2]));
  long long iters = atoll(argv[3]);
  double globalBest = -1e9;
  int restarts = 0;
  while (iters > 0) {
    restarts++;
    int k = 2 + rng() % (2 * N);
    std::vector<uint32_t> gens;
    for (int i = 0; i < k; i++) {
      uint32_t g = 0;
      while (!g) g = rng() & ((1u << N) - 1);
      gens.push_back(g);
    }
    Eval e = evaluate(closure(gens));
    double cur = score(e), best = cur;
    double T = 0.05;
    for (int it = 0; it < 20000 && iters > 0; it++, iters--) {
      std::vector<uint32_t> ng = gens;
      int mv = rng() % 4;
      if (mv == 0 && ng.size() > 1) ng.erase(ng.begin() + rng() % ng.size());
      else if (mv == 1 && ng.size() < 40) {
        uint32_t g = 0;
        while (!g) g = rng() & ((1u << N) - 1);
        ng.push_back(g);
      } else {
        int i = rng() % ng.size();
        uint32_t g = ng[i] ^ (1u << (rng() % N));
        if (!g) continue;
        ng[i] = g;
      }
      Eval ne = evaluate(closure(ng));
      double s = score(ne);
      if (s >= cur || std::exp((s - cur) / T) > std::uniform_real_distribution<double>(0, 1)(rng)) {
        gens = ng; cur = s; e = ne;
        if (s > best) best = s;
        if (s > globalBest) {
          globalBest = s;
          printf("restart %d it %d: |F|=%d nMI=%d mk3slack=%d frankslack=%d score=%.5f gens:",
                 restarts, it, ne.size, ne.nmi, ne.mk3slack, ne.frankslack, s);
          for (uint32_t g : gens) printf(" %x", g);
          printf("\n");
          fflush(stdout);
        }
        if (ne.mk3slack > 0) {
          printf("!!! MK3 COUNTEREXAMPLE CANDIDATE |F|=%d gens:", ne.size);
          for (uint32_t g : gens) printf(" %x", g);
          printf("\n");
          fflush(stdout);
        }
      }
      T *= 0.9997;
    }
  }
  printf("done, best score %.5f\n", globalBest);
  return 0;
}

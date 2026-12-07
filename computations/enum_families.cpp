// enum_families.cpp
//
// Exhaustive check of MK3 on ALL union-closed families F (containing the
// empty set) on the ground set [k], k <= 5, labelled (no isomorph rejection).
// Every lattice with at most k meet-irreducibles is (dually) of this form, so
// k = 5 covers every finite lattice L with |J(L)| <= 5 (|L| up to 32).
//
// Families are enumerated by deciding subsets in decreasing numeric order:
// when subset S is decided, every set numerically larger (in particular every
// S u T) is already decided, so union-closure can be enforced on the fly.
//
// Lattice-form evaluation (see anneal_mk3.cpp): over the distinct
// meet-irreducible members m of F,
//   Frankl : min |down m| <= |F|/2,   MK3 : two smallest |down m| sum <= |F|.
//
// MaxJ-MK3 is also checked: the MK3 pair can be chosen among the MAXIMAL
// join-irreducibles of the dual lattice (inclusion-minimal meet-irreducibles of F).
//
// Build: g++ -O2 -std=c++17 enum_families.cpp -o enum_families
// Usage: ./enum_families k

#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <algorithm>

static int K;
static bool in[1 << 6];
static long long total = 0, mk3fail = 0, frfail = 0, tight = 0, maxjfail = 0;
static int bestSlack = -1000;

static void evaluate() {
  std::vector<int> F;
  for (int s = 0; s < (1 << K); s++) if (in[s]) F.push_back(s);
  int n = (int)F.size();
  total++;
  int top = 0;
  for (int s : F) top |= s;
  std::vector<int> mis, downs;
  for (int x = 0; x < K; x++) {
    if (!(top >> x & 1)) continue;
    int mx = 0;
    for (int s : F) if (!(s >> x & 1)) mx |= s;
    // minimal members strictly above mx
    int nmin = 0;
    for (int s : F) {
      if ((s & mx) != mx || s == mx) continue;
      bool minimal = true;
      for (int t : F) if (t != s && (t & mx) == mx && t != mx && (t & s) == t) { minimal = false; break; }
      if (minimal) nmin++;
    }
    if (nmin != 1) continue;
    if (std::find(mis.begin(), mis.end(), mx) != mis.end()) continue;
    mis.push_back(mx);
    int d = 0;
    for (int s : F) if ((s & mx) == s) d++;
    downs.push_back(d);
  }
  if (downs.empty()) return;  // F = {emptyset}
  // MaxJ-MK3 (dual form): two distinct inclusion-MINIMAL meet-irreducibles
  // (= maximal join-irreducibles of the dual lattice) with |down m1|+|down m2| <= |F|.
  {
    std::vector<int> md;
    for (size_t i = 0; i < mis.size(); i++) {
      bool minimal = true;
      for (size_t j = 0; j < mis.size(); j++)
        if (j != i && (mis[j] & mis[i]) == mis[j]) minimal = false;
      if (minimal) md.push_back(downs[i]);
    }
    if (md.size() >= 2) {
      std::sort(md.begin(), md.end());
      if (md[0] + md[1] > n) maxjfail++;
    }
  }
  std::sort(downs.begin(), downs.end());
  if (2 * downs[0] > n) frfail++;
  if (downs.size() >= 2) {
    int slack = downs[0] + downs[1] - n;
    if (slack > bestSlack) bestSlack = slack;
    if (slack == 0) tight++;
    if (slack > 0) {
      mk3fail++;
      printf("MK3_FAIL:");
      for (int s : F) printf(" %d", s);
      printf("\n");
    }
  }
}

static void rec(int s) {
  if (s == 0) { in[0] = true; evaluate(); return; }
  // option: exclude s
  in[s] = false;
  rec(s - 1);
  // option: include s, if s | t is included for every included t > s
  bool ok = true;
  for (int t = s + 1; t < (1 << K); t++) if (in[t] && !in[s | t]) { ok = false; break; }
  if (ok) { in[s] = true; rec(s - 1); in[s] = false; }
}

int main(int argc, char **argv) {
  K = argc > 1 ? atoi(argv[1]) : 4;
  if (K > 5) { fprintf(stderr, "k <= 5 only\n"); return 1; }
  rec((1 << K) - 1);
  printf("k=%d families=%lld frankl_fail=%lld mk3_fail=%lld mk3_tight=%lld best_slack=%d maxJ_mk3_fail=%lld\n", K, total,
         frfail, mk3fail, tight, bestSlack, maxjfail);
  return 0;
}

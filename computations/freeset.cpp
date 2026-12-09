// For T given by W-runs on Z_k: options O(y,d) (bitsets over c) for every y in W, freeable points, compatibility graph,
// and greedy/branching search for a large set F with a common option per class, also requiring pairs inside F to fire in T
// (joint absorption of every subset X of F needs: for each class d a common c valid for T u {y} for each y in F AND
// for pairs {y, y'} inside F with difference +-d: y + c in T (if y' = y + d)).
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <bitset>
#include <algorithm>
using namespace std;
const int MK = 1024; typedef bitset<MK> BS;
int k, H; vector<char> W;
bool inT(int x){ return !W[((x % k) + k) % k]; }
int main(int argc, char** argv){
  k = atoi(argv[1]); H = (k - 1) / 2; W.assign(k, 0);
  for (int a = 2; a + 1 < argc; a += 2){ int s = atoi(argv[a]), len = atoi(argv[a+1]); for (int t = 0; t < len; t++) W[(s + t) % k] = 1; }
  BS Tb; for (int x = 0; x < k; x++) if (inT(x)) Tb[x] = 1;
  auto validC = [&](const vector<int>& L){ BS C; for (int c = 0; c < k; c++){ bool ok = true; for (int x : L) if (!inT(x + c)){ ok = false; break; } if (ok) C[c] = 1; } return C; };
  vector<int> Wl; for (int x = 0; x < k; x++) if (W[x]) Wl.push_back(x);
  int n = Wl.size(); vector<vector<BS>> O(n, vector<BS>(H + 1));
  vector<int> fr;
  for (int a = 0; a < n; a++){ int y = Wl[a]; bool ok = true;
    for (int d = 1; d <= H; d++){ vector<int> L; for (int x = 0; x < k; x++){ bool p = inT(x) || x == y; int x2 = (x + d) % k; bool q = inT(x2) || x2 == y; if (p && q) L.push_back(x); }
      O[a][d] = validC(L); if (O[a][d].none()) ok = false; }
    if (ok) fr.push_back(a); }
  printf("k=%d |W|=%d freeable points (%zu):", k, n, fr.size()); for (int a : fr) printf(" %d", Wl[a]); printf("\n");
  // compatibility graph among freeable points
  int edges = 0; vector<vector<char>> comp(fr.size(), vector<char>(fr.size(), 0));
  for (size_t u = 0; u < fr.size(); u++) for (size_t v = u + 1; v < fr.size(); v++){
    bool ok = true; for (int d = 1; d <= H && ok; d++) if ((O[fr[u]][d] & O[fr[v]][d]).none()) ok = false;
    comp[u][v] = comp[v][u] = ok; if (ok) edges++; }
  printf("compatible pairs: %d\n", edges);
  for (size_t u = 0; u < fr.size(); u++){ int deg = 0; for (size_t v = 0; v < fr.size(); v++) deg += comp[u][v]; if (deg) printf("  %d: deg %d\n", Wl[fr[u]], deg); }
  // greedy: largest jointly-free set (common option per class across all members, ignoring pairs inside F)
  vector<int> best;
  for (size_t s0 = 0; s0 < fr.size(); s0++){ vector<int> F = {(int)s0}; vector<BS> cur(H + 1); for (int d = 1; d <= H; d++) cur[d] = O[fr[s0]][d];
    for (size_t v = 0; v < fr.size(); v++){ if (v == s0) continue; bool ok = true; for (int d = 1; d <= H && ok; d++) if ((cur[d] & O[fr[v]][d]).none()) ok = false;
      if (ok){ F.push_back(v); for (int d = 1; d <= H; d++) cur[d] &= O[fr[v]][d]; } }
    if (F.size() > best.size()) best = F; }
  printf("greedy jointly free set (size %zu):", best.size()); for (int v : best) printf(" %d", Wl[fr[v]]); printf("\n");
}

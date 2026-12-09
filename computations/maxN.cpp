// Exact max over complete phi of N(T) = #{X subset W : every d-pair inside T u X fires into T}, restricted to X inside a
// candidate set F (all freeable points). For each class d and each subset X of F: Opt_d(X) = {c : L_d(T u X) + c subset T}.
// Then N_max = max size of a family of subsets (containing the empty set) with a common c per class. Exact search.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <bitset>
#include <algorithm>
using namespace std;
const int MK = 1024; typedef bitset<MK> BS;
int k, H; BS Tb, FULLB;
BS rotl(const BS& b, int s){ s = ((s % k) + k) % k; if (!s) return b; return ((b << s) | (b >> (k - s))) & FULLB; }
BS opts(const BS& S, int d){ BS L = S & rotl(S, -d); BS C = FULLB; for (int x = L._Find_first(); x < k && C.any(); x = L._Find_next(x)) C &= rotl(Tb, -x); return C; }
int nF; vector<vector<BS>> Opt; // Opt[mask][d]
int best = 0; vector<int> bestFam;
void search(vector<int>& fam, vector<BS>& cur, int next){
  if ((int)fam.size() > best){ best = fam.size(); bestFam = fam; }
  if ((int)fam.size() + ((1 << nF) - next) <= best) return;
  for (int X = next; X < (1 << nF); X++){
    bool ok = true; vector<BS> nc(H + 1);
    for (int d = 1; d <= H && ok; d++){ nc[d] = cur[d] & Opt[X][d]; if (nc[d].none()) ok = false; }
    if (!ok) continue;
    fam.push_back(X); search(fam, nc, X + 1); fam.pop_back();
    if ((int)fam.size() + ((1 << nF) - X - 1) <= best) return;
  }
}
int main(int argc, char** argv){
  k = atoi(argv[1]); H = (k - 1) / 2; for (int x = 0; x < k; x++) FULLB[x] = 1;
  BS Wb; for (int a = 2; a + 1 < argc; a += 2){ int s = atoi(argv[a]), len = atoi(argv[a+1]); for (int t = 0; t < len; t++) Wb[(s + t) % k] = 1; }
  Tb = FULLB & ~Wb;
  vector<int> F; for (int y = 0; y < k; y++) if (Wb[y]){ BS S = Tb; S[y] = 1; bool ok = true; for (int d = 1; d <= H && ok; d++) if (opts(S, d).none()) ok = false; if (ok) F.push_back(y); }
  nF = F.size(); printf("k=%d freeable:", k); for (int y : F) printf(" %d", y); printf("\n");
  if (nF > 16){ printf("too many\n"); return 0; }
  Opt.assign(1 << nF, vector<BS>(H + 1));
  for (int X = 0; X < (1 << nF); X++){ BS S = Tb; for (int j = 0; j < nF; j++) if (X >> j & 1) S[F[j]] = 1; for (int d = 1; d <= H; d++) Opt[X][d] = opts(S, d); }
  vector<int> fam = {0}; vector<BS> cur(H + 1); for (int d = 1; d <= H; d++) cur[d] = Opt[0][d];
  search(fam, cur, 1);
  printf("max N(T) over complete phi = %d (N(empty) = k + 1 = %d). Family:", best, k + 1);
  for (int X : bestFam){ printf(" {"); for (int j = 0; j < nF; j++) if (X >> j & 1) printf("%d,", F[j]); printf("}"); } printf("\n");
}

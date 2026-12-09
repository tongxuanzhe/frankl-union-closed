// Scan 3-run configurations W = [0,l1) u [l1+g1, +l2) u [.., +l3) on Z_k; report configs with >= MINF freeable points
// and the size of a greedy jointly-free set. Usage: ./scan3 k l1lo l1hi l2lo l2hi l3lo l3hi g1lo g1hi g2lo g2hi [MINF]
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <bitset>
using namespace std;
const int MK = 1024; typedef bitset<MK> BS;
int k, H; BS Tb, FULLB;
BS rotl(const BS& b, int s){ s = ((s % k) + k) % k; if (!s) return b; return ((b << s) | (b >> (k - s))) & FULLB; }
int main(int argc, char** argv){
  k = atoi(argv[1]); H = (k - 1) / 2; for (int x = 0; x < k; x++) FULLB[x] = 1;
  int r[10]; for (int j = 0; j < 10; j++) r[j] = atoi(argv[2 + j]); int MINF = argc > 12 ? atoi(argv[12]) : 2;
  long long cfgs = 0;
  for (int l1 = r[0]; l1 <= r[1]; l1++) for (int l2 = r[2]; l2 <= r[3]; l2++) for (int l3 = r[4]; l3 <= r[5]; l3++){
    int n = l1 + l2 + l3; if (n > H || l1 < 1 || l2 < 1 || l3 < 1) continue;
    for (int g1 = r[6]; g1 <= r[7]; g1++) for (int g2 = r[8]; g2 <= r[9]; g2++){
      int g3 = k - n - g1 - g2; if (g1 < 1 || g2 < 1 || g3 < 1) continue; cfgs++;
      BS Wb; for (int t = 0; t < l1; t++) Wb[t] = 1; for (int t = 0; t < l2; t++) Wb[l1 + g1 + t] = 1; for (int t = 0; t < l3; t++) Wb[l1 + g1 + l2 + g2 + t] = 1;
      Tb = FULLB & ~Wb;
      vector<int> fr; vector<vector<BS>> O;
      for (int y = 0; y < k; y++) if (Wb[y]){
        BS S = Tb; S[y] = 1; bool ok = true; vector<BS> oy(H + 1);
        for (int d = 1; d <= H && ok; d++){
          BS L = S & rotl(S, -d); BS C = FULLB;
          for (int x = L._Find_first(); x < k && C.any(); x = L._Find_next(x)) C &= rotl(Tb, -x);
          if (C.none()) ok = false; else oy[d] = C;
        }
        if (ok){ fr.push_back(y); O.push_back(oy); }
      }
      if ((int)fr.size() >= MINF){
        // greedy jointly free
        size_t best = 0; vector<int> bestF;
        for (size_t s0 = 0; s0 < fr.size(); s0++){ vector<BS> cur = O[s0]; vector<int> F = {fr[s0]};
          for (size_t v = 0; v < fr.size(); v++){ if (v == s0) continue; bool ok = true; for (int d = 1; d <= H && ok; d++) if ((cur[d] & O[v][d]).none()) ok = false;
            if (ok){ F.push_back(fr[v]); for (int d = 1; d <= H; d++) cur[d] &= O[v][d]; } }
          if (F.size() > best){ best = F.size(); bestF = F; } }
        int absorb = 0; int ay = -1, ay2 = -1;
        for (size_t u = 0; u < fr.size(); u++) for (size_t v = u + 1; v < fr.size(); v++){
          BS S = Tb; S[fr[u]] = 1; S[fr[v]] = 1; bool ok = true;
          for (int d = 1; d <= H && ok; d++){ BS L = S & rotl(S, -d); BS C = FULLB; for (int x = L._Find_first(); x < k && C.any(); x = L._Find_next(x)) C &= rotl(Tb, -x); if (C.none()) ok = false; }
          if (ok){ absorb++; ay = fr[u]; ay2 = fr[v]; } }
        printf("k=%d l=(%d,%d,%d) g=(%d,%d,%d) freeable %zu jointly %zu absorbable-pairs %d (%d,%d):", k, l1, l2, l3, g1, g2, g3, fr.size(), best, absorb, ay, ay2); for (int y : bestF) printf(" %d", y); printf("\n"); fflush(stdout);
      }
    }
  }
  fprintf(stderr, "k=%d configs %lld\n", k, cfgs);
}

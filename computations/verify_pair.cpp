// Independent brute force: given k and T (as runs of W), points y1, y2: for every class d = 1..H list the common options
// c in Z_k with: every pair {x, x+d} inside T u {y1} fires x + c in T, and same for T u {y2}. Report classes with none.
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
int main(int argc, char** argv){
  int k = atoi(argv[1]); int y1 = atoi(argv[2]), y2 = atoi(argv[3]);
  vector<char> W(k, 0);
  for (int a = 4; a + 1 < argc; a += 2){ int s = atoi(argv[a]), len = atoi(argv[a+1]); for (int t = 0; t < len; t++) W[(s + t) % k] = 1; }
  int n = 0; for (int x = 0; x < k; x++) n += W[x];
  int H = (k - 1) / 2; printf("k=%d |W|=%d |T|=%d  y1=%d (in W: %d) y2=%d (in W: %d)\n", k, n, k - n, y1, W[y1], y2, W[y2]);
  auto inT = [&](int x){ return !W[((x % k) + k) % k]; };
  int bad = 0; long long totalOpts = 0; vector<int> firstOpt(H + 1, -1);
  for (int d = 1; d <= H; d++){
    int cnt = 0;
    for (int c = 0; c < k; c++){
      bool ok = true;
      for (int yy : {y1, y2}){
        for (int x = 0; x < k && ok; x++){
          bool a = inT(x) || x == yy; int x2 = (x + d) % k; bool b = inT(x2) || x2 == yy;
          if (a && b && !inT(x + c)) ok = false;
        }
        if (!ok) break;
      }
      if (ok){ cnt++; if (firstOpt[d] < 0) firstOpt[d] = c; }
    }
    totalOpts += cnt; if (!cnt){ bad++; printf("  class %d: NO common option\n", d); }
  }
  printf("classes without a common option: %d of %d\n", bad, H);
  if (!bad){ printf("common options (first per class):"); for (int d = 1; d <= H; d++) printf(" %d:%d", d, firstOpt[d]); printf("\n"); }
}

// Notes 13.19, Lemma 13.43: for two-run W, counts points where class H is hard, split into the separated case (doubled arcs
// at least two points apart on both sides) and the overlapping case. Usage: ./tworun_caseA kmax
// two-run W (step 1). Doubled coords: arcs At_j = 2I_j u (2I_j - 1). Case A: both cyclic gaps between At_1, At_2 have >= 2 points.
// Count points y with class H hard, split by case.
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
int main(int argc,char**argv){ int K2=atoi(argv[1]); for(int k=5;k<=K2;k+=2){ int H=(k-1)/2; long long hA=0,hB=0,ptsB=0;
  for(int n=2;n<=H;n++) for(int a=1;a<n;a++){ int b=n-a,m=k-n; for(int p=1;p<m;p++){
    vector<char> W(k,0); for(int x=0;x<a;x++) W[x]=1; for(int x=0;x<b;x++) W[a+p+x]=1;
    vector<int> lab(k,0); // doubled-coordinate cover: label 1 or 2 for arc membership
    for(int x=0;x<k;x++) if(W[x]){ int r=(x<a)?1:2; int u=(2*x)%k, v=(2*x-1+k)%k; lab[u]|=r; lab[v]|=r; }
    // case A: no point has both labels, and no position with label 1 adjacent (distance 1 or 2) to label 2 across a gap < 2
    bool A=true; for(int u=0;u<k;u++){ if(lab[u]==3) A=false; for(int s=1;s<=2;s++){ int v=(u+s)%k; if((lab[u]==1&&lab[v]==2)||(lab[u]==2&&lab[v]==1)) A=false; } }
    for(int y=0;y<k;y++) if(W[y]){ bool hard=!W[(y+H)%k]&&!W[(y-H+k)%k]; if(!A) ptsB++; if(hard){ if(A) hA++; else hB++; } } }}
  printf("k=%d: H hard in case A %lld, H hard in case B %lld (case-B points %lld)\n",k,hA,hB,ptsB);} }

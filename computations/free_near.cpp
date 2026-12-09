// Notes 13.18, Computation 13.41 (near-compatible pairs). Usage: ./free_near k  (k prime, k <= 23)
// For prime k: over all T (|T|>k/2, up to rotation) and all pairs y1,y2 in W, count classes with no common option.
// Report histogram of #failing classes, and for pairs failing in exactly one class, the ratio lambda = d/e (as +-class).
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <map>
using namespace std; typedef uint64_t u64; int k; u64 FULL;
u64 rot(u64 m,int s){s=((s%k)+k)%k; if(!s) return m; return ((m<<s)|(m>>(k-s)))&FULL;}
int inv(int a){for(int x=1;x<k;x++) if((long long)a*x%k==1) return x; return 0;}
int main(int argc,char**argv){k=atoi(argv[1]);FULL=(1ULL<<k)-1;int H=(k-1)/2;
 map<int,long long> hist; map<int,long long> lam1; map<pair<int,int>,long long> lam2; vector<u64> Kd(H+1);
 for(u64 m=1;m<FULL;m+=2){int sz=__builtin_popcountll(m); if(2*sz<=k) continue;
  bool rep=true; for(int s=1;s<k&&rep;s++){u64 r=rot(m,s); if((r&1)&&r<m) rep=false;} if(!rep) continue;
  u64 T=m; for(int d=1;d<=H;d++){u64 L=T&rot(T,-d),K=FULL; for(u64 r=L;r;r&=r-1) K&=rot(T,-__builtin_ctzll(r)); Kd[d]=K;}
  vector<int> W; for(int y=0;y<k;y++) if(!(T>>y&1)) W.push_back(y);
  int n=W.size(); vector<vector<u64>> O(n,vector<u64>(H+1));
  for(int i=0;i<n;i++){int y=W[i]; for(int d=1;d<=H;d++){u64 o=Kd[d]; if(T>>((y+d)%k)&1) o&=rot(T,-y); if(T>>((y-d+k)%k)&1) o&=rot(T,-(y-d)); O[i][d]=o;}}
  for(int i=0;i<n;i++) for(int j=i+1;j<n;j++){int e=(W[j]-W[i]+k)%k; int ie=inv(e); int f=0, d1=-1,d2=-1;
   for(int d=1;d<=H;d++) if(!(O[i][d]&O[j][d])){ if(f==0) d1=d; else if(f==1) d2=d; f++; }
   hist[f]++;
   auto lam=[&](int d){int l=(int)((long long)d*ie%k); return min(l,k-l);};
   if(f==1) lam1[lam(d1)]++;
   if(f==2){int a=lam(d1),b=lam(d2); if(a>b) swap(a,b); lam2[{a,b}]++;}
  }}
 printf("k=%d failing-class histogram:",k); for(auto&p:hist) printf(" %d:%lld",p.first,p.second); printf("\n");
 printf(" exactly-one failing class, lambda=d/e:"); for(auto&p:lam1) printf(" %d:%lld",p.first,p.second); printf("\n");
 printf(" exactly-two, lambda pairs:"); for(auto&p:lam2) printf(" (%d,%d):%lld",p.first.first,p.first.second,p.second); printf("\n");
}

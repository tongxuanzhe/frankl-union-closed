// Notes 13.19 (negative result): per T, number of points of W whose hard classes all lie in B(T), and how many are freeable. Usage: ./bcover k
// count points y in W whose hard classes (y+-d in T) all lie in B(T); also points with O(y,d) nonempty for all d (freeable)
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <map>
using namespace std; typedef uint64_t u64; int k; u64 FULL;
u64 rot(u64 m,int s){s=((s%k)+k)%k; if(!s) return m; return ((m<<s)|(m>>(k-s)))&FULL;}
int main(int argc,char**argv){k=atoi(argv[1]);FULL=(1ULL<<k)-1;int H=(k-1)/2; map<pair<int,int>,long long> h; u64 Kd[40];
 for(u64 m=1;m<FULL;m+=2){int sz=__builtin_popcountll(m); if(2*sz<=k) continue;
  bool rep=true; for(int s=1;s<k&&rep;s++){u64 r=rot(m,s); if((r&1)&&r<m) rep=false;} if(!rep) continue;
  u64 T=m; for(int d=1;d<=H;d++){u64 L=T&rot(T,-d),K=FULL; for(u64 r=L;r;r&=r-1) K&=rot(T,-__builtin_ctzll(r)); Kd[d]=K;}
  int nb=0,nf=0;
  for(int y=0;y<k;y++) if(!(T>>y&1)){bool cov=true,fr=true; for(int d=1;d<=H;d++){ bool hard=(T>>((y+d)%k)&1)&&(T>>((y-d+k)%k)&1); if(!hard) continue;
     u64 K=Kd[d]&~(1ULL|(1ULL<<d)); if(!K) cov=false; u64 o=K&rot(T,-y)&rot(T,-(y-d)); if(!o) fr=false; }
     if(cov) nb++; if(cov&&fr) nf++; }
  h[{nb,nf}]++; }
 printf("k=%d (#points with hard classes in B, #freeable): ",k); for(auto&p:h) printf(" (%d,%d):%lld",p.first.first,p.first.second,p.second); printf("\n");}

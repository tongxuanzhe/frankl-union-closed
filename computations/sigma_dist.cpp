// Notes 13.19: distribution of sigma = b - (m - H) over all T with |T| > k/2 and over T with a freeable point. Usage: ./sigma_dist k
// histogram of sigma = b - (m - H) over all T with |T| > k/2 (up to rotation), and over T with a freeable point
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <map>
using namespace std; typedef uint64_t u64; int k; u64 FULL;
u64 rot(u64 m,int s){s=((s%k)+k)%k; if(!s) return m; return ((m<<s)|(m>>(k-s)))&FULL;}
int main(int argc,char**argv){k=atoi(argv[1]);FULL=(1ULL<<k)-1;int H=(k-1)/2; map<int,long long> all, fr; u64 Kd[40];
 for(u64 m=1;m<FULL;m+=2){int sz=__builtin_popcountll(m); if(2*sz<=k) continue;
  bool rep=true; for(int s=1;s<k&&rep;s++){u64 r=rot(m,s); if((r&1)&&r<m) rep=false;} if(!rep) continue;
  u64 T=m; int b=0; for(int d=1;d<=H;d++){u64 L=T&rot(T,-d),K=FULL; for(u64 r=L;r;r&=r-1) K&=rot(T,-__builtin_ctzll(r)); Kd[d]=K; if(K&~(1ULL|(1ULL<<d))) b++;}
  int sig=b-(sz-H); all[sig]++;
  bool any=false; for(int y=0;y<k&&!any;y++) if(!(T>>y&1)){bool ok=true; for(int d=1;d<=H&&ok;d++){u64 o=Kd[d]; if(T>>((y+d)%k)&1) o&=rot(T,-y); if(T>>((y-d+k)%k)&1) o&=rot(T,-(y-d)); if(!o) ok=false;} if(ok) any=true;}
  if(any) fr[sig]++; }
 printf("k=%d sigma over all T:",k); for(auto&p:all) printf(" %d:%lld",p.first,p.second); printf("\n  sigma over T with a freeable point:"); for(auto&p:fr) printf(" %d:%lld",p.first,p.second); printf("\n");}

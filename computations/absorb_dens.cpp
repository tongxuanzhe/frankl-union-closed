// For every T (up to rotation, any size 1..k-2), all pairs (and triples) y1,y2(,y3) in W: is X={y1,y2} jointly absorbable
// (for every class d some c with L_d(T u X) + c subset T)? Report, per |T|, #T with an absorbable pair,
// and per |T| the max number of freeable points. Usage: ./absorb_dens k
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <map>
using namespace std; typedef uint64_t u64; int k; u64 FULL;
u64 rot(u64 m,int s){s=((s%k)+k)%k; if(!s) return m; return ((m<<s)|(m>>(k-s)))&FULL;}
int H;
bool hasopt(u64 S, u64 T, int d){ u64 L = S & rot(S,-d); u64 K = FULL; for(u64 r=L;r;r&=r-1){ K &= rot(T,-__builtin_ctzll(r)); if(!K) return false;} return K!=0; }
int main(int argc,char**argv){k=atoi(argv[1]);FULL=(1ULL<<k)-1;H=(k-1)/2;
 map<int,long long> nT, withAbs3, withAbs, withCompat; map<int,int> maxFree; map<int,pair<u64,u64>> ex;
 for(u64 m=1;m<FULL;m+=2){int sz=__builtin_popcountll(m); if(sz>k-2) continue;
  bool rep=true; for(int s=1;s<k&&rep;s++){u64 r=rot(m,s); if((r&1)&&r<m) rep=false;} if(!rep) continue;
  u64 T=m; nT[sz]++;
  bool closed=true; for(int d=1;d<=H&&closed;d++) if(!hasopt(T,T,d)) closed=false; // always true (endpoints) but keep
  vector<int> fr; for(int y=0;y<k;y++) if(!(T>>y&1)){ u64 S=T|(1ULL<<y); bool ok=true; for(int d=1;d<=H&&ok;d++) if(!hasopt(S,T,d)) ok=false; if(ok) fr.push_back(y);}
  if((int)fr.size()>maxFree[sz]) maxFree[sz]=fr.size();
  bool ab=false; bool ab3=false;
  for(size_t a=0;a<fr.size()&&!ab;a++) for(size_t b=a+1;b<fr.size()&&!ab;b++){ u64 S=T|(1ULL<<fr[a])|(1ULL<<fr[b]); bool ok=true; for(int d=1;d<=H&&ok;d++) if(!hasopt(S,T,d)) ok=false; if(ok){ ab=true; ex[sz]={T,(1ULL<<fr[a])|(1ULL<<fr[b])};} }
  for(size_t a=0;a<fr.size()&&!ab3;a++) for(size_t b=a+1;b<fr.size()&&!ab3;b++) for(size_t c=b+1;c<fr.size()&&!ab3;c++){ u64 S=T|(1ULL<<fr[a])|(1ULL<<fr[b])|(1ULL<<fr[c]); bool ok=true; for(int d=1;d<=H&&ok;d++) if(!hasopt(S,T,d)) ok=false; if(ok) ab3=true; }
  if(ab) withAbs[sz]++; if(ab3) withAbs3[sz]++;
 }
 printf("k=%d  |T|: #T  maxFreeable  #T-with-absorbable-pair\n",k);
 for(auto&p:nT) {printf("  %2d: %8lld  %2d  %lld  triples:%lld",p.first,p.second,maxFree[p.first],withAbs[p.first],withAbs3[p.first]); if(withAbs[p.first]){u64 T=ex[p.first].first,X=ex[p.first].second; printf("   T={"); for(int i=0;i<k;i++) if(T>>i&1) printf("%d,",i); printf("} X={"); for(int i=0;i<k;i++) if(X>>i&1) printf("%d,",i); printf("}");} printf("\n");}
}

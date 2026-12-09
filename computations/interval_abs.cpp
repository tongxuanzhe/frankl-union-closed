// T = [0,m) (an interval): largest m with a jointly absorbable pair, for k <= 127.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
using namespace std; typedef unsigned __int128 B; int k,H; B FULL;
B rot(B m,int s){s=((s%k)+k)%k; if(!s) return m; return ((m<<s)|(m>>(k-s)))&FULL;}
static inline int ctz(B x){ uint64_t lo=(uint64_t)x; if(lo) return __builtin_ctzll(lo); return 64+__builtin_ctzll((uint64_t)(x>>64)); }
bool hasopt(B S,B T,int d){ B L=S&rot(S,-d); B K=FULL; while(L){ int i=ctz(L); L&=L-1; K&=rot(T,-i); if(!K) return false;} return K!=0; }
bool ok(B S,B T){ for(int d=1;d<=H;d++) if(!hasopt(S,T,d)) return false; return true; }
int main(int argc,char**argv){ for(k=atoi(argv[1]);k<=atoi(argv[2]);k+=2){ H=(k-1)/2; FULL=(((B)1)<<k)-1; int best=0,by1=-1,by2=-1;
  for(int m=1;m<k-2;m++){ B T=(((B)1)<<m)-1; bool f=false;
    for(int y1=m;y1<k&&!f;y1++){ if(!ok(T|((B)1<<y1),T)) continue; for(int y2=y1+1;y2<k&&!f;y2++){ if(ok(T|((B)1<<y1)|((B)1<<y2),T)){f=true; if(m>best){best=m;by1=y1;by2=y2;}} } } }
  printf("k=%d max interval |T| with absorbable pair: %d (ratio %.3f) e.g. X={%d,%d}\n",k,best,(double)best/k,by1,by2); fflush(stdout);} }

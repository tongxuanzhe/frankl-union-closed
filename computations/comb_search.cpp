// Structured search: T = [p, p+L) u {q + i s : 0 <= i < j} u E (|E| <= e), X = {0, x}, |T| = m.
// Reports any configuration with X jointly absorbable. Usage: ./comb k m e
#include <cstdio>
#include <cstdlib>
#include <cstdint>
using namespace std; typedef unsigned __int128 B; int k,H; B FULL;
B rot(B m,int s){s=((s%k)+k)%k; if(!s) return m; return ((m<<s)|(m>>(k-s)))&FULL;}
static inline int ctz(B x){ uint64_t lo=(uint64_t)x; if(lo) return __builtin_ctzll(lo); return 64+__builtin_ctzll((uint64_t)(x>>64)); }
bool hasopt(B S,B T,int d){ B L=S&rot(S,-d); B K=FULL; while(L){ int i=ctz(L); L&=L-1; K&=rot(T,-i); if(!K) return false;} return K!=0; }
int fails(B S,B T,int cap){ int f=0; for(int d=1;d<=H;d++) if(!hasopt(S,T,d)){ if(++f>=cap) return f;} return f; }
B bit(int i){ return ((B)1)<<(((i%k)+k)%k); }
int main(int argc,char**argv){ k=atoi(argv[1]); int m=atoi(argv[2]); int e=atoi(argv[3]); H=(k-1)/2; FULL=(((B)1)<<k)-1;
 long tested=0, found=0; int bestfail=99;
 for(int p=1;p<=8;p++) for(int s=2;s<=12;s++) for(int j=1;j<=10;j++){
   int L=m-j-e; if(L<2) continue; B I=0; for(int t=0;t<L;t++) I|=bit(p+t);
   if(p+L>=k) continue;
   for(int q=p+L+1;q<k;q++){ B C=0; bool bad=false; for(int i=0;i<j;i++){ int z=q+i*s; if(z>=k){bad=true;break;} C|=bit(z);} if(bad) continue;
     B T0=I|C; if(__builtin_popcountll((uint64_t)T0)+__builtin_popcountll((uint64_t)(T0>>64))!=m-e) continue;
     for(int x=1;x<k;x++){ if((T0>>x)&1) continue;
       B S1=T0|1|bit(x);
       if(e==0){ tested++; int f=fails(S1,T0,bestfail+1); if(f<bestfail){bestfail=f; printf("best fail %d: p=%d L=%d s=%d j=%d q=%d x=%d\n",f,p,L,s,j,q,x); fflush(stdout);} if(f==0) found++; }
       else for(int z=1;z<k;z++){ if(z==x||((T0>>z)&1)) continue; B T=T0|bit(z); tested++; int f=fails(S1|bit(z),T,bestfail+1);
         if(f<bestfail){bestfail=f; printf("best fail %d: p=%d L=%d s=%d j=%d q=%d x=%d E=%d\n",f,p,L,s,j,q,x,z); fflush(stdout);} if(f==0) found++; }
     } } }
 printf("k=%d m=%d e=%d tested %ld found %ld\n",k,m,e,tested,found);
}

// Annealing for a jointly absorbable triple X = {0, 1, z} (WLOG for prime k), |T| = m, T inside [2,k) \ {z}.
// Objective: #classes d in [1,H] with no c: L_d(T u X) + c subset T. Usage: ./anneal_triple k m iters seed
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <algorithm>
#include <cmath>
#include <random>
using namespace std; typedef unsigned __int128 B; int k,H; B FULL;
B rot(B m,int s){s=((s%k)+k)%k; if(!s) return m; return ((m<<s)|(m>>(k-s)))&FULL;}
static inline int ctz(B x){ uint64_t lo=(uint64_t)x; if(lo) return __builtin_ctzll(lo); return 64+__builtin_ctzll((uint64_t)(x>>64)); }
bool hasopt(B S,B T,int d){ B L=S&rot(S,-d); B K=FULL; while(L){ int i=ctz(L); L&=L-1; K&=rot(T,-i); if(!K) return false;} return K!=0; }
int obj(B T,int z){ B S=T|3|((B)1<<z); int f=0; for(int d=1;d<=H;d++) if(!hasopt(S,T,d)) f++; return f; }
int main(int argc,char**argv){ k=atoi(argv[1]); int m=atoi(argv[2]); long iters=atol(argv[3]); int seed=atoi(argv[4]);
  H=(k-1)/2; FULL=(((B)1)<<k)-1; mt19937_64 rng(seed);
  int z=2+rng()%(k-2); vector<int> p; for(int i=2;i<k;i++) if(i!=z) p.push_back(i); shuffle(p.begin(),p.end(),rng); B T=0; for(int i=0;i<m;i++) T|=(B)1<<p[i];
  int cur=obj(T,z), best=cur; double temp=1.5;
  for(long it=0;it<iters;it++){
    B T2=T; int z2=z;
    if(rng()%10==0){ do z2=2+rng()%(k-2); while((T>>z2)&1); }
    else { int a,b; do a=2+rng()%(k-2); while(!((T>>a)&1)); do b=2+rng()%(k-2); while(((T>>b)&1)||b==z); T2=T^((B)1<<a)^((B)1<<b); }
    int v=obj(T2,z2);
    if(v<=cur || exp((cur-v)/temp) > (rng()%1000000)/1e6){ T=T2; z=z2; cur=v; }
    if(cur<best){ best=cur; printf("NEWBEST %d z=%d T=",cur,z); for(int i=0;i<k;i++) if((T>>i)&1) printf("%d,",i); printf("\n"); fflush(stdout);}
    if(cur==0){ printf("FOUND k=%d m=%d z=%d\n",k,m,z); return 0; }
    temp=max(0.1,temp*0.99998);
    if(it%200000==0){ printf("it %ld cur %d best %d temp %.3f\n",it,cur,best,temp); fflush(stdout); if(temp<=0.1) temp=1.5; }
  }
  printf("done best %d\n",best);
}

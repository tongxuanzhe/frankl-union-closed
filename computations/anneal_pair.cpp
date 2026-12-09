// Annealing with the pair fixed at X={0,1} (WLOG for prime k: translate and dilate y'-y to 1).
// Objective: #classes d in [1,H] with no c: L_d(T u X) + c subset T.  T ranges over m-subsets of [2,k).
// Usage: ./anneal_pair k m iters seed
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
int obj(B T){ B S=T|3; int f=0; for(int d=1;d<=H;d++) if(!hasopt(S,T,d)) f++; return f; }
int main(int argc,char**argv){ k=atoi(argv[1]); int m=atoi(argv[2]); long iters=atol(argv[3]); int seed=atoi(argv[4]);
  H=(k-1)/2; FULL=(((B)1)<<k)-1; mt19937_64 rng(seed);
  vector<int> p; for(int i=2;i<k;i++)p.push_back(i); shuffle(p.begin(),p.end(),rng); B T=0; for(int i=0;i<m;i++) T|=(B)1<<p[i];
  int cur=obj(T), best=cur; double temp=1.5;
  for(long it=0;it<iters;it++){
    int a,b; do a=2+rng()%(k-2); while(!((T>>a)&1)); do b=2+rng()%(k-2); while((T>>b)&1);
    B T2=T^((B)1<<a)^((B)1<<b); int v=obj(T2);
    if(v<=cur || exp((cur-v)/temp) > (rng()%1000000)/1e6){ T=T2; cur=v; }
    if(cur<best){ best=cur; printf("NEWBEST %d T=",cur); for(int i=0;i<k;i++) if((T>>i)&1) printf("%d,",i); printf("\n"); fflush(stdout);}
    if(cur==0){ printf("FOUND k=%d m=%d\n",k,m); return 0; }
    temp=max(0.1,temp*0.99998);
    if(it%200000==0){ printf("it %ld cur %d best %d temp %.3f\n",it,cur,best,temp); fflush(stdout); if(temp<=0.1) temp=1.5; }
  }
  printf("done best %d\n",best);
}

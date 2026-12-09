// Simulated annealing for a jointly absorbable pair with |T| = m > k/2 (k <= 127).
// Objective: min over candidate pairs {y,y'} in W of #classes d in [1,H] with no c: L_d(T u {y,y'}) + c subset T.
// Usage: ./anneal_abs k m iters seed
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
int fails(B S,B T,int cap){ int f=0; for(int d=1;d<=H;d++) if(!hasopt(S,T,d)){ if(++f>=cap) return f;} return f; }
int best_y1,best_y2;
int obj(B T){
  vector<pair<int,int>> sy; for(int y=0;y<k;y++) if(!((T>>y)&1)) sy.push_back({fails(T|((B)1<<y),T,H+1),y});
  sort(sy.begin(),sy.end()); int top=min<int>(sy.size(),10); int best=1<<30;
  for(int a=0;a<top;a++) for(int b=a+1;b<top;b++){ int lb=max(sy[a].first,sy[b].first); if(lb>=best) continue;
    int f=fails(T|((B)1<<sy[a].second)|((B)1<<sy[b].second),T,best); if(f<best){best=f;best_y1=sy[a].second;best_y2=sy[b].second;} }
  // add single-point info as a tiebreak: best*4 + (min single fail capped)
  return best*8+min(sy[0].first,7);
}
int main(int argc,char**argv){ k=atoi(argv[1]); int m=atoi(argv[2]); long iters=atol(argv[3]); int seed=atoi(argv[4]);
  H=(k-1)/2; FULL=(((B)1)<<k)-1; mt19937_64 rng(seed);
  vector<int> p(k); for(int i=0;i<k;i++)p[i]=i; shuffle(p.begin(),p.end(),rng); B T=0; for(int i=0;i<m;i++) T|=(B)1<<p[i];
  int cur=obj(T), best=cur; double temp=2.0;
  for(long it=0;it<iters;it++){
    int a,b; do a=rng()%k; while(!((T>>a)&1)); do b=rng()%k; while((T>>b)&1);
    B T2=T^((B)1<<a)^((B)1<<b); int v=obj(T2);
    if(v<=cur || exp((cur-v)/temp) > (rng()%1000000)/1e6){ T=T2; cur=v; }
    if(cur<best){ best=cur; obj(T); printf("NEWBEST pairfail %d single %d pair %d %d T=",cur/8,cur%8,best_y1,best_y2); for(int i=0;i<k;i++) if((T>>i)&1) printf("%d,",i); printf("\n"); fflush(stdout);}
    if(cur/8==0){ obj(T); printf("FOUND k=%d m=%d pair %d %d T=",k,m,best_y1,best_y2); for(int i=0;i<k;i++) if((T>>i)&1) printf("%d,",i); printf("\n"); fflush(stdout); return 0; }
    temp=max(0.15,temp*0.99995);
    if(it%20000==0){ printf("it %ld cur %d (pairfail %d) best %d temp %.3f\n",it,cur,cur/8,best/8,temp); fflush(stdout); if(temp<=0.15) temp=2.0; }
  }
  printf("done best pairfail %d\n",best/8);
}

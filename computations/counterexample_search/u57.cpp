// Targeted search: closure systems on E = M u X, |M| = 7, with the U_{5,7} skeleton
// (any 5 points of M force everything; nothing else concludes a point of M).
// Variable Horn implications P -> x (x in X).  Score = min_e (2 freq_e - n)/n over all points;
// a Frankl counterexample needs score > 0.  Also reports the uniform-average margin on M.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <random>
#include <cmath>
#include <algorithm>
int X, E; std::mt19937_64 rng; const uint32_t MM=0x7f;
struct Imp{uint32_t P; int x;};
double score(const std::vector<Imp>& I,long*nOut,double*avgM){
  uint32_t FULL=(1u<<E)-1; long n=0,freq[32]={0};
  for(uint32_t S=0;S<=FULL;S++){
    if(__builtin_popcount(S&MM)>=5 && S!=FULL) continue;
    bool ok=true; for(auto&im:I) if((im.P&S)==im.P && !(S>>im.x&1)){ok=false;break;}
    if(!ok) continue; n++; for(uint32_t t=S;t;t&=t-1) freq[__builtin_ctz(t)]++;
  }
  *nOut=n; long mn=1L<<40,sm=0; for(int i=0;i<E;i++){ if(freq[i]==n) continue; mn=std::min(mn,2*freq[i]-n);} for(int i=0;i<7;i++) sm+=2*freq[i]-n;
  *avgM=(double)sm/7/n; return (double)mn/n;
}
Imp rnd(){Imp im; im.x=7+rng()%X; int k=1+rng()%4; uint32_t P=0; while(__builtin_popcount(P)<k){int y=rng()%E; if(y!=im.x) P|=1u<<y;} if(__builtin_popcount(P&MM)>4) P&=~(1u<<__builtin_ctz(P&MM)); if(!P)P=1; im.P=P; return im;}
int main(int a,char**v){X=atoi(v[1]);E=7+X;rng.seed(atoll(v[2]));long it=atol(v[3]);double best=-9;
  for(int rs=0;rs<100000;rs++){std::vector<Imp> I; int k=3+rng()%30; for(int i=0;i<k;i++)I.push_back(rnd());
    long n; double av; double cur=score(I,&n,&av); double T=0.02;
    for(long t=0;t<it;t++){auto J=I;int r=rng()%10;
      if(r<4&&!J.empty()) J[rng()%J.size()]=rnd(); else if(r<7) J.push_back(rnd()); else if(J.size()>1) J.erase(J.begin()+rng()%J.size());
      long n2;double av2;double s=score(J,&n2,&av2);
      if(s>=cur||std::uniform_real_distribution<double>(0,1)(rng)<exp((s-cur)/T)){I=J;cur=s;n=n2;av=av2;}
      T=std::max(1e-4,T*0.999);
      if(cur>best){best=cur;printf("rs %d it %ld best %.5f avgM %.5f n=%ld imps=%zu\n",rs,t,best,av,n,I.size());fflush(stdout);
        if(best>0){printf("COUNTEREXAMPLE");for(auto&im:I)printf(" %x>%d",im.P,im.x);printf("\n");return 0;}}}
  }}

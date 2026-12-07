// Search for a Frankl counterexample in closure-system (dual) form:
// ground set E=[m], closure given by Horn implications P -> x (P nonempty, x not in P).
// Closed sets form an intersection-closed family containing E.  Frankl (dual) says some
// point outside cl(empty)=empty lies in at most half of the closed sets.
// Score = min_e (2*freq_e - n) / n   -> counterexample iff score > 0.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <random>
#include <cmath>
#include <algorithm>
int M; std::mt19937_64 rng;
struct Imp{uint32_t P; int x;};
double score(const std::vector<Imp>& I, long* nOut){
  uint32_t FULL=(1u<<M)-1; long n=0; static long freq[32]; for(int i=0;i<M;i++)freq[i]=0;
  // group implications by conclusion for speed
  for(uint32_t S=0;S<=FULL;S++){
    bool ok=true; for(const Imp& im:I){ if((im.P&S)==im.P && !(S>>im.x&1)){ok=false;break;} }
    if(!ok) continue; n++; for(uint32_t t=S;t;t&=t-1) freq[__builtin_ctz(t)]++;
  }
  *nOut=n; long mn=1L<<40; for(int i=0;i<M;i++) mn=std::min(mn,2*freq[i]-n);
  return (double)mn/n;
}
Imp randImp(){ Imp im; int k=1+rng()%4; uint32_t P=0; while(__builtin_popcount(P)<k) P|=1u<<(rng()%M); int x; do x=rng()%M; while(P>>x&1); im.P=P; im.x=x; return im; }
int main(int a,char**v){ M=atoi(v[1]); rng.seed(atoll(v[2])); long it=atol(v[3]);
  double best=-9;
  for(int rs=0;rs<1000000;rs++){
    std::vector<Imp> I; int k=5+rng()%40; for(int i=0;i<k;i++) I.push_back(randImp());
    long n; double cur=score(I,&n); double T=0.03;
    for(long t=0;t<it;t++){
      auto J=I; int r=rng()%10;
      if(r<4 && !J.empty()){ Imp& im=J[rng()%J.size()]; if(rng()%2){ int y=rng()%M; if(y!=im.x){ im.P^=1u<<y; if(!im.P) im.P=1u<<y; } } else { int x=rng()%M; if(!(im.P>>x&1)) im.x=x; } }
      else if(r<7) J.push_back(randImp());
      else if(J.size()>1) J.erase(J.begin()+rng()%J.size());
      long n2; double s=score(J,&n2);
      if(s>=cur || std::uniform_real_distribution<double>(0,1)(rng)<exp((s-cur)/T)){I=J;cur=s;n=n2;}
      T=std::max(1e-4,T*0.9997);
      if(cur>best){best=cur; printf("rs %d it %ld best %.5f n=%ld imps=%zu\n",rs,t,best,n,I.size()); fflush(stdout);
        if(best>0){ printf("COUNTEREXAMPLE"); for(auto&im:I) printf(" %x>%d",im.P,im.x); printf("\n"); fflush(stdout); return 0; } }
    }
  }
}

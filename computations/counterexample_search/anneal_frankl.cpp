// Simulated annealing for a Frankl counterexample: union-closed family F on [n] (13<=n<=20)
// with every element in fewer than |F|/2 members. Score = (2*max_x|F_x| - |F|)/|F|; Frankl fails iff < 0.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <random>
#include <cmath>
#include <algorithm>
int N; std::mt19937_64 rng;
std::vector<char> mark; std::vector<uint32_t> fam;
double score(const std::vector<uint32_t>& g, int cap, int* sz){
  fam.clear(); fam.push_back(0); mark[0]=1;
  for(uint32_t x: g){ size_t m=fam.size(); if(mark[x]) continue;
    for(size_t i=0;i<m;i++){ uint32_t y=fam[i]|x; if(!mark[y]){mark[y]=1;fam.push_back(y);} }
    // closure under union with new elements too
    for(size_t i=m;i<fam.size();i++) for(size_t j=0;j<fam.size() && fam.size()<(size_t)cap;j++){uint32_t y=fam[i]|fam[j]; if(!mark[y]){mark[y]=1;fam.push_back(y);}}
    if(fam.size()>=(size_t)cap) break; }
  int cnt[32]={0}; for(uint32_t s:fam){ mark[s]=0; for(int i=0;i<N;i++) cnt[i]+=s>>i&1; }
  *sz=fam.size(); if(fam.size()>=(size_t)cap) return 1.0;
  int mx=0; for(int i=0;i<N;i++) mx=std::max(mx,cnt[i]);
  return (2.0*mx-fam.size())/fam.size();
}
int main(int a,char**v){N=atoi(v[1]);rng.seed(atoll(v[2]));long it=atol(v[3]);int cap=atoi(v[4]);
  mark.assign(1u<<N,0); uint32_t full=(1u<<N)-1; double best=9;
  for(int rs=0;;rs++){
    std::vector<uint32_t> g; int k=4+rng()%20; for(int i=0;i<k;i++) g.push_back(rng()&full&(rng()|rng()>>3));
    int sz; double cur=score(g,cap,&sz); double T=0.05;
    for(long t=0;t<it;t++){ auto h=g; int r=rng()%10;
      if(r<6&&!h.empty()){ h[rng()%h.size()]^=1u<<(rng()%N); }
      else if(r<8 && h.size()<60) h.push_back(rng()&full&(rng()|rng()));
      else if(h.size()>2) h.erase(h.begin()+rng()%h.size());
      int s2; double sc=score(h,cap,&s2);
      if(sc<=cur || std::uniform_real_distribution<double>(0,1)(rng)<exp((cur-sc)/T)){g=h;cur=sc;sz=s2;}
      T*=0.99995; if(T<1e-4)T=1e-4;
      if(cur<best){best=cur; printf("restart %d iter %ld best %.5f |F|=%d gens=%zu\n",rs,t,best,sz,g.size()); fflush(stdout);
        if(best<0){printf("COUNTEREXAMPLE?"); for(auto x:g)printf(" %x",x); printf("\n"); fflush(stdout); return 0;}}
    }
    if(rs>=40) break;
  }
}

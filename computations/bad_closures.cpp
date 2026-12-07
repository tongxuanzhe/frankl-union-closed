// bad_closures.cpp  --  computer-assisted step of Theorems 2.12 and 2.13 of
// papers/MK3_PAIR_SUM_NOTES.md (C++ successor of bad_closures.py, needed for K = 6).
//
// Lists, up to isomorphism, the closure spaces on [K] (empty set, singletons and
// [K] closed) for which the T-criterion of Cor. 2.11 fails for EVERY pair.
// Subsets are decided in order of increasing size; intersection-closure is enforced
// when a set is added.  Pair graphs (closed 2-sets) are taken one per isomorphism
// class; final spaces are reduced by brute force over all K! relabellings.
//
// Build: g++ -O2 -std=c++17 bad_closures.cpp -o bad_closures
// Usage: ./bad_closures K > list.txt      (K = 5: instant; K = 6: about 15 minutes)
//        each output line "BAD {..} {..} ..." lists the closed sets of size 2..K-1.
// Pruning (exact): pair {i,j} is GOOD iff some closed X has  [K]\cl{i,j} <= X <= [K]\{i,j}.
// When cl{i,j} becomes known (its first closed superset is added) the sets already
// closed are checked for such an X, and afterwards adding such an X is forbidden.  Pairs whose closure has size >= K-1 are good, so at the
// (K-2)/(K-1) boundary every pair must have a closed superset of size <= K-2.
#include <cstdio>
#include <cstdint>
#include <vector>
#include <set>
#include <algorithm>
#include <cstdlib>
#include <ctime>
typedef uint64_t fam;
int K, FULL, NP;
std::vector<int> order, pairI, pairJ, pairM;
std::vector<std::vector<int>> perms;
long long nodes=0, leaves=0, bad=0;
std::set<fam> classes;
static inline int clos(fam F,int S){int c=FULL;for(fam t=F;t;t&=t-1){int T=__builtin_ctzll(t);if((T&S)==S)c&=T;}return c;}
fam relabel(fam F,const std::vector<int>&p){fam G=0;for(fam t=F;t;t&=t-1){int S=__builtin_ctzll(t),R=0;for(int i=0;i<K;i++)if(S>>i&1)R|=1<<p[i];G|=(fam)1<<R;}return G;}
fam canon(fam F){fam b=~(fam)0;for(auto&p:perms){fam G=relabel(F,p);if(G<b)b=G;}return b;}
bool allBad(fam F){for(int q=0;q<NP;q++){int i=pairI[q],j=pairJ[q];int D=clos(F,pairM[q]);int T=FULL&~D;int c=T?clos(F,T):0;if(!(c>>i&1)&&!(c>>j&1))return false;}return true;}
// D[q] = closure of pair q if known (0 = unknown)
void rec(size_t idx, fam F, const int *D){
  nodes++;
  if(idx==order.size()){leaves++; if(allBad(F)){bad++;classes.insert(canon(F));} else {fprintf(stderr,"inconsistency\n");exit(1);} return;}
  int S=order[idx];
  if(__builtin_popcount(S)==K-1 && __builtin_popcount(order[idx-1])<K-1){
    for(int q=0;q<NP;q++) if(!D[q]) return;           // some pair has closure of size >= K-1
  }
  rec(idx+1,F,D);
  // intersection closure
  for(fam t=F;t;t&=t-1){int T=__builtin_ctzll(t);int I=S&T;if(I!=S && !(F>>I&1))return;}
  // adding S must not make a pair with known closure good
  for(int q=0;q<NP;q++) if(D[q]){int T=FULL&~D[q]; if((S&T)==T && !(S&pairM[q])) return;}
  int D2[64]; for(int q=0;q<NP;q++) D2[q]=D[q];
  fam F2=F|((fam)1<<S);
  for(int q=0;q<NP;q++) if(!D2[q] && (S&pairM[q])==pairM[q]){
    D2[q]=S; int T=FULL&~S;
    for(fam t=F2;t;t&=t-1){int X=__builtin_ctzll(t); if((X&T)==T && !(X&pairM[q])) return;}
  }
  rec(idx+1,F2,D2);
}
int main(int argc,char**argv){
  K=atoi(argv[1]);FULL=(1<<K)-1;
  std::vector<int>p(K);for(int i=0;i<K;i++)p[i]=i;
  do perms.push_back(p);while(std::next_permutation(p.begin(),p.end()));
  for(int i=0;i<K;i++)for(int j=i+1;j<K;j++){pairI.push_back(i);pairJ.push_back(j);pairM.push_back((1<<i)|(1<<j));}
  NP=pairM.size();
  for(int s=3;s<=K-1;s++)for(int S=0;S<FULL;S++)if(__builtin_popcount(S)==s)order.push_back(S);
  fam base=((fam)1<<0)|((fam)1<<FULL);for(int i=0;i<K;i++)base|=(fam)1<<(1<<i);
  std::set<fam> seenG; int ng=0; clock_t t0=clock();
  for(long g=0;g<(1L<<NP);g++){
    fam F=base;int D[64]={0};
    for(int q=0;q<NP;q++) if(g>>q&1){F|=(fam)1<<pairM[q];D[q]=pairM[q];}
    fam c=canon(F); if(seenG.count(c))continue; seenG.insert(c);
    bool good=false;   // closed pair whose complement-closed-set condition already holds
    for(int q=0;q<NP && !good;q++) if(D[q]){int T=FULL&~D[q]; for(fam t=F;t;t&=t-1){int X=__builtin_ctzll(t); if((X&T)==T && !(X&pairM[q])) {good=true;break;}}}
    if(!good) rec(0,F,D);
    ng++;
    if(K>=6){fprintf(stderr,"graph %d edges=%d nodes=%lld bad=%lld classes=%zu t=%.1fs\n",ng,__builtin_popcountl(g),nodes,bad,classes.size(),(double)(clock()-t0)/CLOCKS_PER_SEC);}
  }
  printf("K=%d pair-graph classes=%zu nodes=%lld leaves=%lld bad(labelled, pair-graph reps)=%lld bad classes=%zu\n",K,seenG.size(),nodes,leaves,bad,classes.size());
  for(fam F:classes){printf("BAD");for(int S=0;S<=FULL;S++)if(F>>S&1){int s=__builtin_popcount(S);if(s>=2&&s<K){printf(" {");for(int i=0;i<K;i++)if(S>>i&1)printf("%d",i);printf("}");}}printf("\n");}
}

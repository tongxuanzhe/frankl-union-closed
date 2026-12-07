// bad_closures_unpruned.cpp  --  independent cross-check of bad_closures.cpp.
// Same enumeration of closure spaces on [K] (subsets in order of increasing size,
// intersection-closure enforced), but WITHOUT the T-criterion pruning: the only
// pruning is that every pair closure has size <= K-2, and the T-criterion is tested
// at the leaves.  Only pair graphs with at most E closed pairs are processed.
// Build: g++ -O2 -std=c++17 bad_closures_unpruned.cpp -o bad_closures_unpruned
// Usage: ./bad_closures_unpruned K E
// Classify closure spaces on [K] (empty set, singletons, [K] closed) for which the
// T-criterion fails for every pair. Subsets decided in order of increasing size.
#include <cstdio>
#include <cstdint>
#include <vector>
#include <set>
#include <algorithm>
#include <cstdlib>
typedef uint64_t fam;   // bit S set iff subset S of [K] is closed (K<=6)
int K, FULL;
std::vector<int> order;           // subsets of size 2..K-1 in size order
std::vector<int> layerEnd;        // index in order where size changes
std::vector<std::vector<int>> perms;
long long nodes=0, leaves=0, bad=0;
std::set<fam> classes;
static inline int clos(fam F, int S){ int c=FULL; for(fam t=F;t;t&=t-1){int T=__builtin_ctzll(t); if((T&S)==S) c&=T;} return c; }
fam relabel(fam F, const std::vector<int>&p){ fam G=0; for(fam t=F;t;t&=t-1){int S=__builtin_ctzll(t),R=0; for(int i=0;i<K;i++) if(S>>i&1) R|=1<<p[i]; G|=(fam)1<<R;} return G; }
fam canon(fam F){ fam b=~(fam)0; for(auto&p:perms){fam G=relabel(F,p); if(G<b)b=G;} return b; }
bool pairsOK(fam F){ // every pair has closure of size <= K-2 (else good pair)
  for(int i=0;i<K;i++)for(int j=i+1;j<K;j++){ int c=clos(F,(1<<i)|(1<<j)); if(__builtin_popcount(c)>K-2) return false; }
  return true; }
bool allBad(fam F){
  for(int i=0;i<K;i++)for(int j=i+1;j<K;j++){ int D=clos(F,(1<<i)|(1<<j)); int T=FULL&~D; int c=T?clos(F,T):0; if(!(c>>i&1)&&!(c>>j&1)) return false; }
  return true; }
std::vector<fam> pairReps;
void rec(size_t idx, fam F){
  nodes++;
  if(idx==order.size()){ leaves++; if(allBad(F)){ bad++; classes.insert(canon(F)); } return; }
  int S=order[idx];
  int sz=__builtin_popcount(S);
  // at the boundary between size K-2 and K-1 sets: prune on pair closures
  if(sz==K-1 && (idx==0 || __builtin_popcount(order[idx-1])<K-1)){ if(!pairsOK(F)) return; }
  rec(idx+1,F);
  for(fam t=F;t;t&=t-1){int T=__builtin_ctzll(t); int I=S&T; if(I!=S && !(F>>I&1)) return;}
  rec(idx+1,F|((fam)1<<S));
}
int main(int argc,char**argv){
  K=atoi(argv[1]); FULL=(1<<K)-1;
  std::vector<int> p(K); for(int i=0;i<K;i++)p[i]=i;
  do perms.push_back(p); while(std::next_permutation(p.begin(),p.end()));
  for(int s=3;s<=K-1;s++) for(int S=0;S<FULL;S++) if(__builtin_popcount(S)==s) order.push_back(S);
  fam base=((fam)1<<0)|((fam)1<<FULL); for(int i=0;i<K;i++) base|=(fam)1<<(1<<i);
  // layer of pairs: one representative per isomorphism class of the graph of closed pairs
  std::vector<int> pr; for(int S=0;S<FULL;S++) if(__builtin_popcount(S)==2) pr.push_back(S);
  std::set<fam> seenG;
  for(long g=0; g<(1L<<pr.size()); g++){
    fam F=base; for(size_t e=0;e<pr.size();e++) if(g>>e&1) F|=(fam)1<<pr[e];
    if(__builtin_popcountl(g)>atoi(argv[2])) continue; fam c=canon(F); if(seenG.count(c)) continue; seenG.insert(c);
    rec(0,F);
  }
  printf("K=%d pair-graph classes=%zu nodes=%lld leaves=%lld bad(labelled, pair-graph reps)=%lld bad classes=%zu\n",K,seenG.size(),nodes,leaves,bad,classes.size());
  for(fam F:classes){ printf("BAD"); for(int S=0;S<=FULL;S++) if(F>>S&1){int s=__builtin_popcount(S); if(s>=2&&s<K){printf(" {");for(int i=0;i<K;i++) if(S>>i&1) printf("%d",i);printf("}");}} printf("\n"); }
}

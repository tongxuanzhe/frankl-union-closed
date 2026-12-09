// Comb family (notes 13.21): largest |T| with X = {0, k - xoff} jointly absorbable. std::bitset<512>, k <= 511.
// Usage: ./comb_family klo khi s xoff [jmin]
// T = [3, 3+L) u {k-2-s*i : 0 <= i < j} u {k-1}, X = {0, k-xoff}.
#include <cstdio>
#include <cstdlib>
#include <bitset>
using namespace std; const int N=512; typedef bitset<N> B; int k,H; B FULL;
B rot(const B& m,int s){s=((s%k)+k)%k; if(!s) return m; return ((m<<s)|(m>>(k-s)))&FULL;}
bool hasopt(const B& S,const B& T,int d){ B L=S&rot(S,-d); B K=FULL; for(int i=L._Find_first();i<N;i=L._Find_next(i)){ K&=rot(T,-i); if(K.none()) return false;} return K.any(); }
bool ok(const B& S,const B& T){ for(int d=1;d<=H;d++) if(!hasopt(S,T,d)) return false; return true; }
int main(int argc,char**argv){ int s=atoi(argv[3]), xoff=atoi(argv[4]); int jmin=argc>5?atoi(argv[5]):1;
 for(k=atoi(argv[1]);k<=atoi(argv[2]);k+=2){ H=(k-1)/2; FULL.reset(); for(int i=0;i<k;i++) FULL.set(i); int bm=0,bj=0,bL=0;
  for(int j=jmin;j<=(k/s);j++){ B C; C.set(k-1); bool bad=false; for(int i=0;i<j;i++){ int z=k-2-s*i; if(z<=4){bad=true;break;} C.set(z);} if(bad) break;
    int x=k-xoff; if(C[x]) continue;
    for(int L=(k-1)/2-j-1;3+L<k;L++){ B I; for(int t=0;t<L;t++) I.set(3+t); if((I&C).any()) break; if(x>=3&&x<3+L) break; B T=I|C; B S=T; S.set(0); S.set(x);
      if(ok(S,T)){ int m=T.count(); if(m>bm){bm=m;bj=j;bL=L;} } } }
  printf("k=%d s=%d x=k-%d: max m=%d (j=%d L=%d)  k-2m=%d\n",k,s,xoff,bm,bj,bL,k-2*bm); fflush(stdout); }
}

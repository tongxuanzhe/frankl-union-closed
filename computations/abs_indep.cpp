// Independent check (no rotation reduction, no bitmask option sets): for each m, does some T with |T| = m, 0 in T,
// have a pair X = {y1,y2} in W such that every pair inside T u X fires into T for some complete rule?
// Per class d (1..H) we search c in Z_k directly: for all a in S with a+d in S: a+c in T.
// Usage: ./abs_indep k mlo mhi
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std; int k,H;
vector<char> inT, inS;
bool classok(int d){ for(int c=0;c<k;c++){ bool ok=true; for(int a=0;a<k&&ok;a++) if(inS[a]&&inS[(a+d)%k]&&!inT[(a+c)%k]) ok=false; if(ok) return true;} return false; }
bool allok(){ for(int d=1;d<=H;d++) if(!classok(d)) return false; return true; }
int main(int argc,char**argv){ k=atoi(argv[1]); H=(k-1)/2; int mlo=atoi(argv[2]), mhi=atoi(argv[3]);
 inT.assign(k,0); inS.assign(k,0);
 for(int m=mlo;m<=mhi;m++){ long cnt=0, found=0; vector<int> idx(m-1); for(int i=0;i<m-1;i++) idx[i]=i+1;
  while(true){ for(int x=0;x<k;x++) inT[x]=0; inT[0]=1; for(int v:idx) inT[v]=1; cnt++;
    vector<int> fr; for(int y=0;y<k;y++) if(!inT[y]){ inS=inT; inS[y]=1; if(allok()) fr.push_back(y);}
    bool f=false; for(size_t a=0;a<fr.size()&&!f;a++) for(size_t b=a+1;b<fr.size()&&!f;b++){ inS=inT; inS[fr[a]]=1; inS[fr[b]]=1; if(allok()) f=true; }
    if(f) found++;
    int i=m-2; while(i>=0 && idx[i]==k-(m-1-i)) i--; if(i<0) break; idx[i]++; for(int j=i+1;j<m-1;j++) idx[j]=idx[j-1]+1; }
  printf("k=%d m=%d: %ld sets T (0 in T), %ld with an absorbable pair\n",k,m,cnt,found); fflush(stdout);}
}

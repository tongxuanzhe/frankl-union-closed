// Staircase construction for r jointly absorbable points (notes 13.22).
// phi: [1,a1]->0, [a1+1,s-1]->d, [s,g]->s, (g,H]->d.
// I = [a1+1, top], top = H - (r-1)(s+1);  hosting chains i=1..r-1: {-i - t s : 0<=t<i};
// long chains rho=r..a1: {-rho - t s : t>=0, >= -g};  X = {0} u {-i(s+1)}.
// g = largest value <= (k-1-top)/2.  Verifies directly that every pair of S fires into T.
// Usage: ./staircase r kmax   -> smallest odd k (and params) with |T| > k/2, for a1 in [r,4r], s in [2a1, 2a1+2]
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
int K,H; vector<int> ph;
long build(int r,int a1,int s,int k,vector<char>&T,vector<char>&X,int&g){
  K=k;H=(k-1)/2; long top=(long)H-(long)(r-1)*(s+1); if(top<a1+2) return -1;
  g=(int)((k-1-top)/2); if(g>H) g=H; if(g<s) return -1;
  T.assign(k,0); X.assign(k,0); auto md=[&](long v){return (int)(((v%k)+k)%k);};
  for(long v=a1+1;v<=top;v++) T[md(v)]=1;
  for(int i=1;i<r;i++) for(int t=0;t<i;t++) T[md(-i-(long)t*s)]=1;
  for(int rho=r;rho<=a1;rho++) for(long v=-rho;v>=-g;v-=s) T[md(v)]=1;
  X[0]=1; for(int i=1;i<r;i++){ int x=md(-(long)i*(s+1)); if(T[x]||X[x]) return -1; X[x]=1; }
  long cnt=0; for(int i=0;i<k;i++) cnt+=T[i]; return cnt;
}
bool verify(int a1,int s,int g,const vector<char>&T,const vector<char>&X){
  int k=K; vector<int> phi(k,0);
  for(int d=1;d<=H;d++){ int c = d<=a1?0 : d<s? d : d<=g? s : d; phi[d]=c; phi[k-d]=((c-d)%k+k)%k; }
  vector<int> S; for(int i=0;i<k;i++) if(T[i]||X[i]) S.push_back(i);
  for(int a:S) for(int b:S) if(a!=b){ int f=(a+phi[(b-a+k)%k])%k; if(!T[f]) return false; }
  return true;
}
int main(int argc,char**argv){ int r=atoi(argv[1]); int kmax=atoi(argv[2]); int kmin=argc>3?atoi(argv[3]):2*r+3; if(kmin%2==0) kmin++;
  for(int k=kmin;k<=kmax;k+=2){ bool done=false; if(argc>4){ bool pr=true; for(int q=3;q*q<=k;q+=2) if(k%q==0){pr=false;break;} if(!pr) continue; }
    for(int a1=r;a1<=4*r&&!done;a1++) for(int s=2*a1+1;s<=2*a1+3&&!done;s++){
      vector<char>T,X; int g; long m=build(r,a1,s,k,T,X,g); if(m<0||2*m<=k) continue;
      bool ok=verify(a1,s,g,T,X);
      if(!ok) continue; printf("r=%d k=%d a1=%d s=%d g=%d |T|=%ld |T|-k/2=%.1f verified=%d 2^r>=k+2:%d\n",r,k,a1,s,g,m,m-k/2.0,ok,(1L<<r)>=k+2);
      if(ok) done=true; }
    if(done) return 0; }
  printf("r=%d: none up to %d\n",r,kmax);
}

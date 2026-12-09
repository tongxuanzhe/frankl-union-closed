// Notes 13.19: two-run lemma check. Every W = two runs of step 1 (lengths a, b; gaps p, q), every y in W: reports which of the classes
// n, i+1, l-i, H (i = offset of y in its run of length l) is the first hard class with no option ("none" = no certificate). Usage: ./tworun_check k
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <map>
#include <string>
using namespace std; int k,H; vector<char> inT;
bool kills(int y,int d){ int dd=((d%k)+k)%k; if(dd==0) return false; if(!inT[(y+dd)%k]||!inT[(y-dd+k)%k]) return false;
  vector<int> L; for(int x=0;x<k;x++){ bool a=inT[x]||x==y, b=inT[(x+dd)%k]||(x+dd)%k==y; if(a&&b) L.push_back(x);} 
  for(int c=0;c<k;c++){ bool good=true; for(int x:L) if(!inT[(x+c)%k]){good=false;break;} if(good) return false; } return true; }
int main(int argc,char**argv){ k=atoi(argv[1]); H=(k-1)/2; map<string,long long> st; long long tot=0;
  for(int n=2;n<=H;n++) for(int a=1;a<n;a++){ int b=n-a, m=k-n; for(int p=1;p<m;p++){ int q=m-p;
     inT.assign(k,1); for(int x=0;x<a;x++) inT[x]=0; for(int x=0;x<b;x++) inT[a+p+x]=0;
     for(int y=0;y<k;y++) if(!inT[y]){ tot++; int i,l; if(y<a){i=y;l=a;} else {i=y-a-p;l=b;}
       // family: n, i+1, l-i
       string s;
       if(kills(y,n)) s="n"; else if(kills(y,i+1)) s="i+1"; else if(kills(y,l-i)) s="l-i"; else if(kills(y,H)) s="H"; else { s="none"; static int sh=0; if(sh++<20){ printf("a=%d p=%d b=%d q=%d y=%d i=%d l=%d n=%d killers:",a,p,b,q,y,i,l,n); for(int d=1;d<=H;d++) if(kills(y,d)) printf(" %d",d); printf("\n");} }
       st[s]++; } }}
  printf("k=%d (%lld points):",k,tot); for(auto&p:st) printf(" %s:%lld",p.first.c_str(),p.second); printf("\n"); }

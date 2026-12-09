// Notes 13.19: two-run W statistics. For each candidate class n, i+1, l-i, H: how often it is hard for y, and how often it is hard
// but still has an option; also points where none of the four is hard. Usage: ./tworun_hard k
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std; int k,H; vector<char> inT;
bool hard(int y,int d){int dd=((d%k)+k)%k; if(!dd) return false; return inT[(y+dd)%k]&&inT[(y-dd+k)%k];}
bool hasopt(int y,int d){ int dd=((d%k)+k)%k; vector<int> L; for(int x=0;x<k;x++){ bool a=inT[x]||x==y, b=inT[(x+dd)%k]||(x+dd)%k==y; if(a&&b) L.push_back(x);} 
  for(int c=0;c<k;c++){ bool good=true; for(int x:L) if(!inT[(x+c)%k]){good=false;break;} if(good) return true; } return false; }
int main(int argc,char**argv){ k=atoi(argv[1]); H=(k-1)/2; long long hardNotKill[4]={0,0,0,0}, hardCnt[4]={0,0,0,0}, noneHard=0, tot=0;
  for(int n=2;n<=H;n++) for(int a=1;a<n;a++){ int b=n-a, m=k-n; for(int p=1;p<m;p++){ int q=m-p;
     inT.assign(k,1); for(int x=0;x<a;x++) inT[x]=0; for(int x=0;x<b;x++) inT[a+p+x]=0;
     for(int y=0;y<k;y++) if(!inT[y]){ tot++; int i,l; if(y<a){i=y;l=a;} else {i=y-a-p;l=b;}
       int c[4]={n,i+1,l-i,H}; bool any=false;
       for(int j=0;j<4;j++) if(hard(y,c[j])){ any=true; hardCnt[j]++; if(hasopt(y,c[j])) hardNotKill[j]++; }
       if(!any) noneHard++; } }}
  printf("k=%d points %lld; none of the four hard: %lld; hard/hard-but-option: n %lld/%lld, i+1 %lld/%lld, l-i %lld/%lld, H %lld/%lld\n",k,tot,noneHard,
    hardCnt[0],hardNotKill[0],hardCnt[1],hardNotKill[1],hardCnt[2],hardNotKill[2],hardCnt[3],hardNotKill[3]); }

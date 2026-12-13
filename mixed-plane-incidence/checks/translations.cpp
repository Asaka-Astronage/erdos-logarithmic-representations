// Exhaust all p^2 relative translations in an already chosen plane frame.
// The branch profiles are indexed by (h,k) in the order 1,w,2w/(1+w).
#include <cstdint>
#include <algorithm>
#include <cassert>
#include <vector>
using std::int64_t;
extern "C" void best_offset(int p, int w,int q,int same_size,const int64_t* old,
                          const int64_t* f, int64_t* result) {
  const int n=p*p;
  auto red=[p](int a){return a<0?a+p:(a>=p?a-p:a);};
  std::vector<int> ar(p),br(p),cr(p);
  for(int i=0;i<p;i++){
    ar[i]=i*i%p;br[i]=w*ar[i]%p;cr[i]=q*ar[i]%p;
  }
  int best=3*p+1, u=0,v=0,excess=0, bestn=0;
  int64_t minenergy=0;
  for(int a=0;a<p;a++) for(int b=0;b<p;b++) {
    int dx[6],dy[6],m=0;
    for(int x=0;x<p;x++) {
      const int y=red(ar[red(x-a)]+b), z=red(br[red(x+a)]-b);
      // One correction for each extra copy, including triple coincidence.
      if(y==z) {assert(m<6);dx[m]=x;dy[m++]=y;}
      if(cr[x]==y || cr[x]==z) {assert(m<6);dx[m]=x;dy[m++]=cr[x];}
    }
    if(same_size && m!=2) continue;
    int peak=0;int64_t e=0;
    for(int h=0;h<p && peak<=best;h++) {
      const int h0=p*red(h-a),h1=n+p*red(h+a),h2=2*n+p*h;
      int sh[6];for(int j=0;j<m;j++)sh[j]=p*red(h-dx[j]);
      for(int k=0;k<p;k++) {
        int val=f[h0+red(k-b)]+f[h1+red(k+b)]+f[h2+k];
        for(int j=0;j<m;j++)val-=old[sh[j]+red(k-dy[j])];
        if(val>peak)peak=val;
        if(peak>best)break;
        e+=int64_t(val)*val;
      }
    }
    if(peak<best)bestn=0;
    if(peak<=best){
      bestn++;
      if(peak<best || e<minenergy){best=peak;u=a;v=b;minenergy=e;excess=m;}
    }
  }
  result[0]=u;result[1]=v;result[2]=best;result[3]=minenergy;result[4]=excess;result[5]=bestn;
}

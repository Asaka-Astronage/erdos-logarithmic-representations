// All two-parent-channel carry profiles of ordinary lifted quadratics for p<=7.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <tuple>
#include <vector>
using Word=std::uint64_t;
int p,n;Word mask;
Word rot(Word x,int k){return k?((x<<k)&mask)|(x>>(n-k)):x;}
struct Curve{int a,c;std::vector<int> pts;};
struct Profile{int i,j;Word zero,one;bool opp;int peak;};
int main(int argc,char**argv){
 if(argc!=2)return 1;p=std::atoi(argv[1]);if(p!=3&&p!=5&&p!=7)return 1;n=p*p;mask=(Word(1)<<n)-1;
 std::vector<Curve> curves;for(int a=1;a<p;++a)for(int c=0;c<p;++c){
  Curve g{a,c,{}};for(int x=0;x<p;++x)g.pts.push_back(x+p*((a*x*x+c*x)%p));curves.push_back(g);}
 std::vector<Profile> profiles;
 for(int i=0;i<(int)curves.size();++i)for(int j=i;j<(int)curves.size();++j){
  std::vector<int>r(n);for(int x:curves[i].pts)for(int y:curves[j].pts)++r[(x+y)%n];
  Word z=0,o=0;for(int h=0;h<n;++h){if(r[h]==0)z|=Word(1)<<h;if(r[h]==1)o|=Word(1)<<h;}
  profiles.push_back({i,j,z,o,(curves[i].a+curves[j].a)%p==0,*std::max_element(r.begin(),r.end())});
 }
 std::vector<int> best(3,n+1),loc(3),rgt(3),rr(3);
 std::vector<long long>cnt(3);
 for(int b=0;b<(int)profiles.size();++b){auto f=profiles[b];
  for(int k=0;k<n;++k){Word z=rot(f.zero,k),o=rot(f.one,k);
   for(int a=0;a<=b;++a){auto h=profiles[a];
    int t=int(f.opp)+int(h.opp),bad=__builtin_popcountll((h.zero&(z|o))|(h.one&z));++cnt[t];
    if(bad<best[t]){best[t]=bad;loc[t]=a;rgt[t]=b;rr[t]=k;}
   }}}
 for(int t=0;t<=2;++t){auto l=profiles[loc[t]],r=profiles[rgt[t]];
  std::cout<<"{\"p\":"<<p<<",\"opposite_pairs\":"<<t<<",\"profiles\":"<<profiles.size()<<",\"profile_pairs_with_shift\":"<<cnt[t]<<",\"minimum_below_two\":"<<best[t]<<",\"right_shift\":"<<rr[t]<<",\"witness\":[";
  bool first=true;for(int i:{l.i,l.j,r.i,r.j}){std::cout<<(first?"":",")<<"["<<curves[i].a<<","<<curves[i].c<<"]";first=false;}
  std::cout<<"]}"<<std::endl;
 }
}

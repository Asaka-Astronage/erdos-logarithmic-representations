// Independent small-range convolution and actual ordinary decompositions at tail boundaries.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <random>
#include <set>
#include <vector>
using I=std::int64_t;
constexpr int mod=998244353;
int power(int a,int n){I k=1;for(;n;n>>=1,a=I(a)*a%mod)if(n&1)k=k*a%mod;return int(k);}
void ntt(std::vector<int>& v,bool reverse){
    int n=int(v.size());
    for(int i=1,j=0;i<n;i++){
        int h=n>>1; for(; j&h;h>>=1)j^=h; j^=h;if(i<j)std::swap(v[i],v[j]);
    }
    for(int len=2;len<=n;len*=2){
        int root=power(3,(mod-1)/len); if(reverse)root=power(root,mod-2);
        if(power(root,len/2)!=mod-1)throw 1;
        for(int l=0;l<n;l+=len){
            I w=1;for(int j=0;j<len/2;j++,w=w*root%mod){
                int a=v[l+j],b=int(v[l+j+len/2]*w%mod);
                v[l+j]=a+b>=mod?a+b-mod:a+b;
                v[l+j+len/2]=a<b?a-b+mod:a-b;
            }
        }
    }
    if(reverse){I inv=power(n,mod-2);for(int& x:v)x=int(x*inv%mod);}
}
void need(bool ok){if(!ok)throw std::runtime_error("four-shell verification failed");}
int main(int argc,char** argv){
    need(argc==2);std::ifstream f(argv[1]);I end=0,count=0;f>>end>>count;
    need(end==174305788&&count==61471);
    constexpr I s=65541, N=I(1)<<32, B=5*s;
    std::vector<I> F,points;const std::array<I,8> digits={0,1,3,5,6,8,14,18};
    const std::set<I> rm={1580,24603,43353,43355,43356,2328,9653,10453,18926,22603,24600,24601,28103,28105,43350,43351,63178,63180};
    for(I x;f>>x;){
        F.push_back(x);for(I d:digits){I a=25*x+d;
            if(a>=2 && a<2*s && !rm.count(a))points.push_back(a);
            if(s+a<N)points.push_back(s+a);
        }
    }
    for(I e:{904,913,894,2809,834,2124,1738,2140,94,2130,949,9,80,1719,2531,15,376,7696,4,76,7,212})points.push_back(e);
    std::sort(points.begin(),points.end());points.erase(std::unique(points.begin(),points.end()),points.end());
    need(I(F.size())==count&&points.size()==490100);
    std::vector<int> coeff(1<<20);for(I a:points){if(a>=B)break;coeff[a]=1;}
    ntt(coeff,false);for(int& a:coeff)a=int(I(a)*a%mod);ntt(coeff,true);
    for(I n=0;n<B;n++)coeff[n]=(coeff[n]+1)/2;
    for(I a:points){if(a*a>=B)break;
        auto start=std::lower_bound(points.begin(),points.end(),std::max(a,a*a-a));
        for(;start!=points.end()&&*start+a<B;start++)coeff[*start+a]--;
    }
    std::array<I,6> ends={4,16,256,65536,2*s,B};std::array<int,5> peaks={3,12,58,139,142};
    for(int i=0;i<5;i++)need(*std::max_element(coeff.begin()+ends[i],coeff.begin()+ends[i+1])==peaks[i]);
    need(!coeff[4]&&!coeff[5]&&*std::min_element(coeff.begin()+6,coeff.begin()+B)>0);
    std::set<I> tests;for(I i=0;i<25;i++){tests.insert(B+i);tests.insert(N-1-i);}
    for(I t=1<<19;t<N;t*=2){tests.insert(t-1);tests.insert(t);tests.insert(t+1);}
    std::mt19937 rng(715011);for(int i=0;i<40;i++)tests.insert(B+(I(rng())%(N-B)));
    int max_sample=0,min_sample=999;
    for(I n:tests){
        I r=(n-2*s)%25,k=(n-2*s)/25;
        I i=0,j=std::upper_bound(F.begin(),F.end(),k)-F.begin()-1;
        while(i<=j&&F[i]+F[j]!=k){if(F[i]+F[j]<k)i++;else j--;}
        need(i<=j);bool found=false;
        for(I a:digits)for(I b:digits)if(a+b==r){
            I x=s+25*F[i]+a,y=s+25*F[j]+b;
            need(x+y==n&&std::binary_search(points.begin(),points.end(),x)&&std::binary_search(points.begin(),points.end(),y));
            need(x>=s&&y>=s&&s*s>n);found=true;
        }
        need(found);i=0;j=std::upper_bound(points.begin(),points.end(),n)-points.begin()-1;
        int exact=0;while(i<=j){I a=points[i],b=points[j];
            if(a+b<n)i++;else if(a+b>n)j--;else {if(a*a>n)exact++;i++;j--;}
        }
        max_sample=std::max(max_sample,exact);min_sample=std::min(min_sample,exact);
    }
    need(min_sample>=1&&max_sample<=142);
    std::cout<<"NTT length/modulus "<<coeff.size()<<' '<<mod<<"; all balanced sums 6.."<<B-1<<"; peaks 3 12 58 139 142\n";
    std::cout<<"tail boundary and random integers, minimum and maximum actual balanced unordered representations "<<tests.size()<<' '<<min_sample<<' '<<max_sample<<"\n";
}

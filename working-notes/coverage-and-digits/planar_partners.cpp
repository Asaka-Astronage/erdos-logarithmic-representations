// All translation-normalized partners of p points to the standard lifted parabola.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <vector>
using B=std::uint64_t;
static int p,n;
static B mask;
static std::vector<B> cu;
static std::vector<std::vector<int>> holes,wit;
static long long lists=0;
B shift(B s,int k){return k?((s<<k)&mask)|(s>>(n-k)):s;}
void rec(int last,B s,std::vector<int>& v){
    if((int)v.size()<p){for(int x=last+1;x<=n-(p-(int)v.size());++x){
        v.push_back(x);rec(x,s|(B(1)<<x),v);v.pop_back();}return;}
    for(int x:v)if(shift(s,(n-x)%n)<s)return;
    ++lists;int cnt[64]={},ks=0;for(int a:v)for(int b:v)ks=std::max(ks,++cnt[(a+b)%n]);
    for(int c=1;c<p;++c){
        B z=0;int freq[64]={},km=0;
        for(int x:v){B row=shift(cu[c],x);z|=row;
            while(row){int y=__builtin_ctzll(row);row&=row-1;km=std::max(km,++freq[y]);}}
        int k=std::max(ks,km),h=n-__builtin_popcountll(z),idx=c*(p+1)+k;
        if(h<holes[c][k]){holes[c][k]=h;wit[idx]=v;}
    }
}
int main(int argc,char**argv){if(argc!=2)return 1;p=std::atoi(argv[1]);if(p<3||p>7)return 1;
    n=p*p;mask=(B(1)<<n)-1;cu.assign(p,0);holes.assign(p,std::vector<int>(p+1,n+1));wit.resize(p*(p+1));
    for(int c=1;c<p;++c)for(int x=0;x<p;++x)cu[c]|=B(1)<<(x+p*(c*x*x%p));
    std::vector<int> v={0};rec(0,1,v);
    for(int c=1;c<p;++c){std::cout<<"{\"p\":"<<p<<",\"curvature\":"<<c<<",\"partner_translation_orbits\":"<<lists<<",\"budget\":[";
        int best=n+1,which=-1;for(int k=2;k<=p;++k){if(holes[c][k]<best){best=holes[c][k];which=c*(p+1)+k;}
            if(k!=2)std::cout<<",";std::cout<<"{\"K\":"<<k<<",\"min_holes\":";if(which<0)std::cout<<"null";
            else{std::cout<<best<<",\"witness\":[";for(int i=0;i<p;++i)std::cout<<(i?",":"")<<wit[which][i];std::cout<<"]";}std::cout<<"}";}
        std::cout<<"]}"<<std::endl;}
}

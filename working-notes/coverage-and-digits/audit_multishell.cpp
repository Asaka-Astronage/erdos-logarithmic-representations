#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <iostream>

using Bits=std::bitset<232>;
using Wide=__uint128_t;
const int goals[]={31,47,63,71,79,95,103,111,113,114};
struct Result {
    unsigned long long solutions=0;
    std::array<int,5> minima={200,200,200,200,200};
};
int main(){
    std::array<int,115> cap{};
    std::array<Result,115> results{};
    std::array<bool,115> needed{};
    for(int r:goals)needed[r]=true;
    for(int n=1;n<=114;n++)while((cap[n]+1)*(cap[n]+1)<=n)cap[n]++;
    auto inspect=[&](int r,Wide labels){
        auto &res=results[r];res.solutions++;
        std::array<int,5> sums{};
        std::array<int,64> coherent{};
        for(int m=2;m<=r;m*=2){
            const uint64_t mask=(uint64_t(-1)>>(64-m));  // widths through 64
            uint64_t old=uint64_t(labels)&mask, late=uint64_t(labels>>m)&mask;
            int one=200,two=200,all=200;
            std::array<int,64> cost{};
            for(int s=0;s<m;s++){
                uint64_t q=s?((old<<s)|(old>>(m-s)))&mask:old;
                cost[s]=__builtin_popcountll(late&~q);
                if(std::min(s,m-s)<=1)one=std::min(one,cost[s]);
                if(std::min(s,m-s)<=2)two=std::min(two,cost[s]);
                all=std::min(all,cost[s]);
            }
            sums[0]+=cost[0];sums[1]+=one;sums[2]+=two;sums[3]+=all;
            for(int s=0;s<64;s++)coherent[s]+=cost[s%m];
        }
        sums[4]=*std::min_element(coherent.begin(),coherent.end());
        for(unsigned k=0;k<sums.size();k++)res.minima[k]=std::min(res.minima[k],sums[k]);
    };
    auto dfs=[&](auto&& self,int n,int holes,Wide labels,Bits pts,Bits once,Bits twice)->void{
        if(needed[n-1])inspect(n-1,labels);
        if(n>114)return;
        int skipped=holes+!once[n];
        if(skipped<=cap[n])self(self,n+1,skipped,labels,pts,once,twice);
        Bits add=pts<<n;add.set(2*n);
        if((add&twice).none()){
            pts.set(n);self(self,n+1,holes,labels|(Wide(1)<<n),pts,once|add,twice|(once&add));
        }
    };
    dfs(dfs,2,0,3,Bits(3),Bits(7),Bits());
    for(int r:goals){
        const auto &z=results[r];
        std::cout<<"{\"R\":"<<r<<",\"valid\":"<<z.solutions<<",\"no_shift\":"<<z.minima[0]
                 <<",\"width1\":"<<z.minima[1]<<",\"width2\":"<<z.minima[2]
                 <<",\"independent\":"<<z.minima[3]<<",\"coherent\":"<<z.minima[4]<<"}\n";
    }
}

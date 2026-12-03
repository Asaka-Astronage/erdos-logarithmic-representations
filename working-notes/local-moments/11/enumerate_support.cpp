#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
#include <cstdlib>
using Bits=__uint128_t;
Bits bit(int x){return Bits(1)<<x;}
int pop(Bits x){return __builtin_popcountll((uint64_t)x)+__builtin_popcountll((uint64_t)(x>>64));}
int first(Bits x){auto lo=(uint64_t)x;return lo?__builtin_ctzll(lo):64+__builtin_ctzll((uint64_t)(x>>64));}
int m,k;
Bits blocked[128][128]{};
std::array<int,16> picked{0,1};
std::uint64_t leaves=0,nodes=0;
void search(int depth,Bits choices){
    ++nodes;
    if(depth==k){
        for(int i=0;i<k;i++)std::cout<<picked[i]<<" ";std::cout<<"\n";
        ++leaves;
        return;
    }
    int left=pop(choices);
    while(left-->=k-depth){
        int v=first(choices);
        choices ^= bit(v);
        Bits bad=0;
        for(int i=0;i<depth;i++)bad|=blocked[picked[i]][v];
        picked[depth]=v;
        search(depth+1,choices&~bad);
    }
}
int main(int argc,char** argv){
    if(argc!=2)return 1; k=std::atoi(argv[1]); if(k!=13 && k!=14)return 1; m=k*(k+1)/2;
    for(int a=0;a<m;a++)for(int b=a+1;b<m;b++){
        Bits z=bit(((a+b)*((m+1)/2))%m)|bit((2*m+2*a-b)%m)|bit((2*m+2*b-a)%m);
        if(a>0)z|=bit((a+b)%m)|bit(b-a)|bit((m+a-b)%m);
        if(a==0)z|=bit(m-b)|bit((2*b)%m)|bit(b*((m+1)/2)%m);
        blocked[a][b]=blocked[b][a]=z;
    }
    Bits available=(bit(m)-1)&~(Bits(3)|blocked[0][1]);
    search(2,available);
    Bits nonunits=0;
    for(int v=1;v<m;v++)if(std::gcd(v,m)>1)nonunits|=bit(v);
    search(1,nonunits);
    std::cerr<<"normalized candidates "<<leaves<<" nodes "<<nodes<<"\n";
}

// Exhaust all small primitive quadratic congruences and recover a valid common step directly from the roots.
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
int omega(int a){int n=0;for(int p=2;p<=a;p++)if(a%p==0){n++;while(a%p==0)a/=p;}return n;}
int main(){
    int solvable=0,even=0,classes=0,max_classes=0;
    for(int q=2;q<=36;q++){
        std::vector<int> steps;for(int l=1;l<=q;l++)if(q%l==0&&l*l%q==0)steps.push_back(l);
        for(int a=0;a<q;a++)for(int b=0;b<q;b++)for(int c=0;c<q;c++){
            if(std::gcd(std::gcd(a,b),std::gcd(q,c))!=1)continue;
            std::uint64_t roots=0;for(int u=0;u<q;u++)if((a*u*u+b*u+c)%q==0)roots|=std::uint64_t(1)<<u;
            if(!roots)continue;bool found=false;
            for(int l:steps){
                auto test=roots;for(int u=0;u<q;u++)if(roots>>u&1)test|=std::uint64_t(1)<<((u+l)%q);
                if(test!=roots)continue;int count=__builtin_popcountll(roots)*l/q;
                if(count>4*(1<<omega(l*l/q)))continue;
                for(int u=0;u<l;u++)if(roots>>u&1){
                    int aa=a*l*l/q,bb=(2*a*u*l+b*l)/q,cc=(a*u*u+b*u+c)/q;
                    for(int t:{-3,-1,2,5}){int x=u+l*t;
                        if(q*(aa*t*t+bb*t+cc)!=a*x*x+b*x+c)throw 1;}
                }
                classes+=count;max_classes=std::max(max_classes,count);found=true;break;
            }
            if(!found)throw std::runtime_error("missing residue-step certificate");
            solvable++;if(!(q&1))even++;
        }
    }
    std::cout<<"moduli 2..36; solvable primitive coefficient triples, even moduli, recovered classes, largest class count "<<solvable<<' '<<even<<' '<<classes<<' '<<max_classes<<'\n';
}

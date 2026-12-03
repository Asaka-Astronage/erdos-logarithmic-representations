// Check minimality independently by exhausting all one-shorter test sets containing forced targets.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
using Bits=std::uint64_t;
int pop(Bits n){return __builtin_popcountll(n);}
void need(bool x){if(!x)throw 1;}
std::vector<Bits> tops(int base,int col){
    std::vector<Bits> ans;
    for(int parent=0;parent<16;parent++)if(pop(parent)==2){
        int residues[2],l=0;for(int i=0;i<4;i++)if(parent>>i&1)residues[l++]=i;
        for(int a=0;a<16;a++)if(pop(a)==2)for(int b=0;b<16;b++)if(pop(b)==2){
            Bits m=0;for(int j=0;j<4;j++){
                if(a>>j&1)m|=Bits(1)<<(col+base*(residues[0]+4*j));
                if(b>>j&1)m|=Bits(1)<<(col+base*(residues[1]+4*j));
            }ans.push_back(m);
        }
    }
    return ans;
}
void test(int base,int quota,const std::vector<int>&w){
    const int n=16*base;Bits universe=(Bits(1)<<n)-2,W=0,forced=0;
    for(int i:w)W|=Bits(1)<<i;
    std::set<Bits> holes;auto right=base==1?std::vector<Bits>{0}:tops(base,1);
    for(Bits a:tops(base,0))for(Bits b:right){Bits mask=a|b,sums=0;
        for(Bits c=mask;c;c&=c-1)sums|=mask<<__builtin_ctzll(c);
        Bits miss=universe&~sums;need(pop(miss&W)>=quota);holes.insert(miss);
        if(pop(miss)==quota)forced|=miss;
    }
    need((forced&W)==forced);
    std::vector<Bits> optional,check;
    for(int i=1;i<n;i++)if(!(forced>>i&1))optional.push_back(Bits(1)<<i);
    for(Bits c:holes)if(pop(c&forced)<quota)check.push_back(c);
    std::sort(check.begin(),check.end(),[](Bits a,Bits b){return pop(a)<pop(b);});
    int choose=pop(W)-1-pop(forced),tried=0;
    if(choose>=0){
        std::vector<int> select(optional.size());std::fill(select.end()-choose,select.end(),1);
        do{Bits s=forced;for(int i=0;i<int(select.size());i++)if(select[i])s|=optional[i];
            bool fails=false;for(Bits c:check)if(pop(c&s)<quota){fails=true;break;}need(fails);tried++;
        }while(std::next_permutation(select.begin(),select.end()));
    }
    std::cout<<"terminal, quota, forced, minimum, one-shorter candidate sets checked "<<n<<' '<<quota<<' '<<pop(forced)<<' '<<pop(W)<<' '<<tried<<'\n';
}
int main(){test(1,6,{1,2,3,5,6,7,8,9,11,12,13,14,15});
    test(2,3,{1,3,4,6,8,10,11,12,14,16,18,24,25,26,28,29,30,31});}

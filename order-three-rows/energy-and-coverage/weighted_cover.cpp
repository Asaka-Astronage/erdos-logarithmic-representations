// Single exchanges with additional weight on repeatedly uncovered targets.
#include <algorithm>
#include <array>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>
using namespace std;
int main(){
    int p,k,steps;cin>>p>>k>>steps;int N=p*p*p;
    vector<int> pts(k),best;for(int &a:pts)cin>>a;best=pts;
    vector<array<int,3>> coord(N);
    for(int i=0;i<N;i++)coord[i]={i/p/p,i/p%p,i%p};
    auto plus=[&](int a,int b){int n=0;for(int j=0;j<3;j++){
        int z=coord[a][j]+coord[b][j];n=n*p+(z>=p?z-p:z);}return n;};
    auto minus=[&](int a,int b){int n=0;for(int j=0;j<3;j++){
        int z=coord[a][j]-coord[b][j];n=n*p+(z<0?z+p:z);}return n;};
    vector<int> twice(N),third(N);for(int a=0;a<N;a++){
        twice[a]=plus(a,a);third[plus(a,twice[a])]=a;}
    int incumbent=N;
    vector<int> weight(N,1);
    mt19937 rng(817255);
    for(int it=0;it<steps;it++){
        if(it%500==0){pts=best;fill(weight.begin(),weight.end(),1);}
        int rm=rng()%k;
        vector<char> in(N),pair(N),covered(N);
        vector<int> base;for(int j=0;j<k;j++)if(j!=rm){base.push_back(pts[j]);in[pts[j]]=1;}
        for(size_t i=0;i<base.size();i++)for(size_t j=i;j<base.size();j++){
            int s=plus(base[i],base[j]);pair[s]=1;
            for(size_t l=j;l<base.size();l++)covered[plus(s,base[l])]=1;}
        vector<int> cost(N),holes;
        for(int h=0;h<N;h++)if(!covered[h]){
            holes.push_back(h);int w=weight[h];
            for(int x=0;x<N;x++)if(!pair[minus(h,x)]&&!in[minus(h,twice[x])]&&third[h]!=x)cost[x]+=w;
        }
        int lowest=1e9,chosen=pts[rm],count=0;
        for(int x=0;x<N;x++)if(!in[x]){
            if(cost[x]<lowest){lowest=cost[x];count=0;}
            if(cost[x]==lowest&&rng()%++count==0)chosen=x;
        }
        pts[rm]=chosen;int missed=0;
        for(int h:holes)if(!pair[minus(h,chosen)]&&!in[minus(h,twice[chosen])]&&third[h]!=chosen){
            missed++;if(it%4==0)weight[h]++;}
        if(missed<incumbent){incumbent=missed;best=pts;cerr<<it<<" "<<missed<<"\n";}
        if(!missed)break;
    }
    cout<<incumbent<<"\n";for(auto x:best)cout<<x<<" ";cout<<"\n";
}

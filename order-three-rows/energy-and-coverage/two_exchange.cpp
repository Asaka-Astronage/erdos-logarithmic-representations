// Two-point cover repair. Every accepted move is scored on all old holes.
#include <algorithm>
#include <array>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>
using namespace std;
struct Space {
    int p,N;
    vector<array<int,3>> coord;
    vector<int> twice, half,third;
    Space(int prime):p(prime),N(p*p*p),coord(N),twice(N),half(N),third(N){
        for(int i=0;i<N;i++) coord[i]={i/(p*p),i/p%p,i%p};
        for(int i=0;i<N;i++){
            twice[i]=add(i,i); half[twice[i]]=i; third[add(i,twice[i])]=i;
        }
    }
    int add(int a,int b) const {
        int s=0;
        for(int j=0;j<3;j++){int v=coord[a][j]+coord[b][j];s=s*p+(v>=p?v-p:v);}
        return s;
    }
    int sub(int a,int b) const {
        int s=0;
        for(int j=0;j<3;j++){int v=coord[a][j]-coord[b][j];s=s*p+(v<0?v+p:v);}
        return s;
    }
};
int main(){
    int p,limit; cin>>p>>limit; Space g(p); mt19937 rng(23055);
    vector<int> best(3*p); for(int& a:best) cin>>a;
    vector<int> cur=best; int incumbent=g.N, current=g.N;
    for(int iteration=0;iteration<limit;iteration++){
        if(iteration%30==0){cur=best;current=incumbent;}
        shuffle(cur.begin(),cur.end(),rng);
        vector<int> base(cur.begin()+2,cur.end());
        vector<char> in(g.N),pair(g.N),covered(g.N);
        for(int a:base)in[a]=1;
        for(int a:base)for(int b:base)pair[g.add(a,b)]=1;
        for(int a:base)for(int b:base)for(int c:base)covered[g.add(g.add(a,b),c)]=1;
        vector<int> holes;
        for(int i=0;i<g.N;i++)if(!covered[i])holes.push_back(i);
        shuffle(holes.begin(),holes.end(),rng);
        vector<vector<char>> single(holes.size(),vector<char>(g.N));
        vector<vector<int>> diff(holes.size(),vector<int>(g.N));
        vector<int> score(g.N),order(g.N);iota(order.begin(),order.end(),0);
        for(size_t h=0;h<holes.size();h++)for(int x=0;x<g.N;x++){
            diff[h][x]=g.sub(holes[h],x);
            single[h][x]=pair[diff[h][x]]||in[g.sub(holes[h],g.twice[x])]||g.third[holes[h]]==x;
            score[x]+=single[h][x];}
        shuffle(order.begin(),order.end(),rng);
        stable_sort(order.begin(),order.end(),[&](int a,int b){return score[a]>score[b];});
        int chosen_x=-1,chosen_y=-1,retain=0;
        int threshold=min(4,current+1);
        for(int j=0;j<96;j++){
            int x=order[j]; if(in[x])continue;
            vector<int> todo;
            for(size_t h=0;h<holes.size();h++)if(!single[h][x])todo.push_back(h);
            for(int y=0;y<g.N;y++){
                if(in[y]||x==y)continue;
                int misses=0;
                for(int h:todo){
                    if(single[h][y])continue;
                    int d=diff[h][x];
                    if(in[g.sub(d,y)]||g.twice[y]==d||diff[h][y]==g.twice[x])continue;
                    if(++misses>threshold)break;
                }
                if(misses>threshold)continue;
                if(misses<threshold){threshold=misses;retain=0;}
                if(rng()%++retain==0){chosen_x=x;chosen_y=y;}
                if(threshold==0)break;
            }
            if(threshold==0)break;
        }
        if(chosen_x!=-1){
            cur[0]=chosen_x;cur[1]=chosen_y;current=threshold;
            if(current<incumbent){best=cur;incumbent=current;
                cerr<<"iteration "<<iteration<<" holes "<<current<<"\n";}
            if(!current)break;
        }
    }
    cout<<incumbent<<"\n";for(int a:best)cout<<a<<" ";cout<<"\n";
}

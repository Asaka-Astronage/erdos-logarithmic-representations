// Choose an entire next rank pair simultaneously, for closed equal-cardinality models.
// Coordinates are normalized, 0 is in both sets, and all sum caps are global.
#include <algorithm>
#include <chrono>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using Steady=chrono::steady_clock;
struct RankSearch {
    int K,g,d,limit,sec,best=-1;
    vector<int> A{0},B{0},C,U,V,wA,wB;
    unsigned long long nodes=0,count=0;
    bool stopped=false,clipped=false;
    Steady::time_point started=Steady::now();
    RankSearch(int k,int h,int delta,int lim,int seconds)
        : K(k),g(h),d(delta),limit(lim),sec(seconds),C(2*lim+3),U(C),V(C) {
        C[0]=U[0]=V[0]=1;
    }
    bool legal(int x,const vector<int>& own,const vector<int>& other,const vector<int>& self) const {
        if(self[2*x]>=g) return false;
        for(int u:own) if(self[x+u]>=g) return false;
        for(int v:other) if(C[x+v]>=K) return false;
        return true;
    }
    void alter(int x,const vector<int>& own,const vector<int>& other,vector<int>& self,int sign) {
        self[2*x]+=sign;
        for(int u:own) self[x+u]+=sign;
        for(int v:other) C[x+v]+=sign;
    }
    void walk(int hole,bool same) {
        ++nodes;
        if((nodes&262143)==0 && Steady::now()-started>chrono::seconds(sec)) { stopped=true; return; }
        while(hole<=limit && C[hole]) ++hole;
        if(hole>limit) {clipped=true;return;}
        if(max(A.back(),B.back())<=hole && hole-1>=best) {
            if(hole-1>best) {best=hole-1; count=0; wA=A;wB=B;}
            ++count;
        }
        // A valid final support inside [0,T+1] cannot skip the present hole
        // with both next coordinates. For a larger T that hole must be filled.
        int high=min(hole+d,limit);
        if(hole+d>limit) clipped=true; // conservative upper-bound flag
        for(int x=A.back()+1;x<=high;++x) {
            int lo=max(B.back()+1,x-d), hi=min({x+d, x>hole?hole:high,limit});
            if(same) lo=max(lo,x);
            if(lo>hi || !legal(x,A,B,U)) continue;
            alter(x,A,B,U,1);
            A.push_back(x);
            for(int y=lo;y<=hi;++y) if(legal(y,B,A,V)) {
                alter(y,B,A,V,1);
                B.push_back(y);
                walk(hole,same && x==y);
                B.pop_back();
                alter(y,B,A,V,-1);
                if(stopped) break;
            }
            A.pop_back();
            alter(x,A,B,U,-1);
            if(stopped) break;
        }
    }
    void array(const vector<int>& v) {
        cout<<"[";
        for(size_t i=0;i<v.size();++i) {if(i) cout<<','; cout<<v[i];}
        cout<<"]";
    }
    void run() {
        walk(0,true);
        cout<<"{\"K\":"<<K<<",\"g\":"<<g<<",\"d\":"<<d<<",\"limit\":"<<limit
            <<",\"best_T\":"<<best<<",\"count\":"<<count<<",\"nodes\":"<<nodes
            <<",\"stopped\":"<<(stopped?"true":"false")<<",\"clipped\":"<<(clipped?"true":"false")
            <<",\"A\":"; array(wA); cout<<",\"B\":"; array(wB);cout<<"}\n";
    }
};
int main(int argc,char** argv) {
    if(argc!=6) return 2;
    int k=atoi(argv[1]),g=atoi(argv[2]),d=atoi(argv[3]),limit=atoi(argv[4]),seconds=atoi(argv[5]);
    if(k<1 || g<1 || d<0 || limit<d || seconds<1) return 2;
    RankSearch(k,g,d,limit,seconds).run();
}

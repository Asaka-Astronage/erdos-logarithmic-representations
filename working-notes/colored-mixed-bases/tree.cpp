// Exhaustive integer-prefix tree. Coordinates of points are shifted down by 1.
// Usage: tree K g d depth global|local [coverage_start]; d=-1 omits rank & equal size.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <map>
#include <string>
#include <utility>
#include <vector>
using namespace std;

struct Search {
    int K, g, d, depth, start;
    bool global;
    bool distinct=false;
    vector<int> A,B,C,U,V;
    vector<unsigned long long> levels;
    vector<map<int,unsigned long long>> failures;
    // Best endpoint indexed by the exact maximum rank gap of a closed pair.
    vector<int> by_gap;
    bool capture_frontier = false;
    vector<pair<vector<int>,vector<int>>> frontier;
    int best = -1;
    unsigned long long total = 0;
    vector<pair<vector<int>,vector<int>>> examples;
    static constexpr int sample_limit = 256;

    Search(int k, int s, int r, int h, bool all, int n0)
      : K(k), g(s), d(r), depth(h), start(n0), global(all), C(2*h+3), U(C), V(C),
        levels(h+1), failures(h+1), by_gap(h+1,-1) {}

    // Count all representations involving the new point(s), and undo with step=-1.
    int change(int t, bool x, bool y, int step) {
        int flags = 0;
        auto update = [&](vector<int>& counts, int n, int bound, int bit) {
            counts[n] += step;
            if (global && counts[n] > bound) flags |= bit;
        };
        if (x) {
            for (int a:A) update(U,t+a,g,4);
            if(!distinct) update(U,2*t,g,4);
            for (int b:B) update(C,t+b,K,2);
        }
        if (y) {
            for (int b:B) update(V,t+b,g,8);
            if(!distinct) update(V,2*t,g,8);
            for (int a:A) update(C,t+a,K,2);
        }
        if (x && y) update(C,2*t,K,2);
        return flags;
    }
    void record(int target) {
        if (target < max(best,start)) return;
        if (target > best) { best=target; total=0; examples.clear(); }
        ++total;
        if (examples.size()<sample_limit) examples.emplace_back(A,B);
    }
    void walk(int t, bool identical, int parent_gap) {
        if (t>depth) return;
        for (int mask=0;mask<4;++mask) {
            bool x=mask&1, y=mask&2;
            if (identical && y && !x) continue; // first differing point in A
            int flags=change(t,x,y,1);
            int oldmat=min(A.size(),B.size());
            if (x) A.push_back(t);
            if (y) B.push_back(t);
            int na=A.size(), nb=B.size(), matched=min(na,nb);
            int gap = parent_gap;
            if (matched>oldmat) gap=max(gap,abs(A[matched-1]-B[matched-1]));
            if (d>=0 && gap>d) flags |= 16;
            if (!flags && na==nb && t-1>=start) by_gap[gap]=max(by_gap[gap],t-1);
            if (!flags && (d<0 || na==nb)) record(t-1);
            if (d>=0 && ((na>nb && A[nb]+d<=t) || (nb>na && B[na]+d<=t))) flags |= 16;
            if (t>=start && !C[t]) flags |= 1;
            if (!global && t>=start) {
                if (C[t]>K) flags |= 2;
                if (U[t]>g) flags |= 4;
                if (V[t]>g) flags |= 8;
            }
            if (flags) ++failures[t][flags];
            else {
                ++levels[t];
                if (capture_frontier && t==depth) {
                    if (frontier.size()>=10000) throw runtime_error("frontier exceeds 10000 pairs");
                    frontier.emplace_back(A,B);
                }
                walk(t+1,identical && x==y,gap);
            }
            if (x) A.pop_back();
            if (y) B.pop_back();
            change(t,x,y,-1);
        }
    }
    template <class T> void arr(const vector<T>& v) {
        cout<<"[";
        for (size_t i=0;i<v.size();++i) {if(i) cout<<","; cout<<v[i];}
        cout<<"]";
    }
    void run() {
        walk(0,true,0);
        cout<<"{\"K\":"<<K<<",\"g\":"<<g<<",\"d\":"<<d<<",\"global\":"<<(global?"true":"false")
            <<",\"distinct\":"<<(distinct?"true":"false")<<",\"start\":"<<start<<",\"depth\":"<<depth<<",\"best_T\":"<<best<<",\"count\":"<<total<<",\"levels\":";
        arr(levels); cout<<",\"by_gap\":"; arr(by_gap); cout<<",\"failures\":[";
        for(int i=0;i<=depth;++i) {
            if(i) cout<<","; cout<<"{"; bool first=true;
            for(auto [f,c]:failures[i]) {if(!first) cout<<",";first=false;cout<<"\""<<f<<"\":"<<c;}
            cout<<"}";
        }
        cout<<"],\"examples\":[";
        for(size_t i=0;i<examples.size();++i) {
            if(i) cout<<","; cout<<"[";arr(examples[i].first);cout<<",";arr(examples[i].second);cout<<"]";
        }
        cout<<"],\"frontier\":[";
        for(size_t i=0;i<frontier.size();++i) {
            if(i) cout<<","; cout<<"[";arr(frontier[i].first);cout<<",";arr(frontier[i].second);cout<<"]";
        }
        cout<<"]}\n";
    }
};
int main(int argc, char** argv) {
    if(argc<6 || argc>8) return 2;
    int k=atoi(argv[1]),g=atoi(argv[2]),d=atoi(argv[3]),depth=atoi(argv[4]);
    int start=argc>=7?atoi(argv[6]):0;
    string mode=argv[5];
    if(k<1 || g<1 || d < -1 || depth<1 || depth>4096 || start<0 ||
       (mode!="global" && mode!="local" && mode!="distinct")) return 2;
    Search search(k,g,d,depth,mode!="local",start);
    search.distinct=mode=="distinct";
    if(argc==8 && string(argv[7])!="frontier") return 2;
    search.capture_frontier=argc==8;
    search.run();
}

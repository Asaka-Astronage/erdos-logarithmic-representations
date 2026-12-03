// Compare the existential projection of the DIMACS formula on membership
// variables with direct integer counting, for every pair of short sets.
#include <cadical.hpp>
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <vector>

using std::vector;

bool satisfies(const vector<int>& a, const vector<int>& b, int T, int start,
               int K, int g, int d, int mode, bool relaxed) {
    int hi = relaxed ? T : T+1;
    vector<int> c(2*hi+1), u(2*hi+1), v(2*hi+1);
    for (int x : a) for (int y : b) ++c[x+y];
    auto self = [mode](const vector<int>& side, vector<int>& counts) {
        for (int x : side) for (int y : side)
            if (x<y || (x==y && mode!=2)) ++counts[x+y];
    };
    self(a,u);
    self(b,v);
    for (int n=0; n<=2*hi; ++n) {
        bool in = start<=n && n<=T;
        if (in && c[n]==0) return false;
        if ((in || mode!=1) && (c[n]>K || u[n]>g || v[n]>g)) return false;
    }
    if (d<0) return true;
    if (!relaxed && a.size()!=b.size()) return false;
    size_t i=0;
    for (; i<std::min(a.size(), b.size()); ++i)
        if (std::abs(a[i]-b[i])>d) return false;
    if (i<a.size() && a[i]+d<=hi) return false;
    if (i<b.size() && b[i]+d<=hi) return false;
    return true;
}

int main(int argc, char** argv) {
    if (argc!=10) return 2;
    int T=std::atoi(argv[2]), start=std::atoi(argv[3]), K=std::atoi(argv[4]);
    int g=std::atoi(argv[5]), d=std::atoi(argv[6]), mode=std::atoi(argv[7]);
    bool relaxed=std::atoi(argv[8]);
    int minimum=std::atoi(argv[9]); // >=0 means select any horizon in [minimum,T]
    int hi=relaxed ? T : T+1, len=hi+1;
    CaDiCaL::Solver solver;
    solver.set("quiet",1);
    int vars=0;
    if (solver.read_dimacs(argv[1],vars)) return 3;
    for (int i=1; i<=2*len; ++i) solver.freeze(i);
    int total=1<<(2*len), sat=0;
    for (int mask=0; mask<total; ++mask) {
        vector<int> a,b;
        for (int i=0; i<2*len; ++i) {
            bool present=mask&(1<<i);
            solver.assume(present ? i+1 : -i-1);
            if (present) (i<len ? a : b).push_back(i%len);
        }
        bool expected=false;
        for (int t=minimum<0 ? T : minimum; t<=T; ++t) {
            int bound=relaxed ? t : t+1;
            if ((!a.empty() && a.back()>bound) || (!b.empty() && b.back()>bound)) continue;
            if (satisfies(a,b,t,start,K,g,d,mode,relaxed)) expected=true;
        }
        int result=solver.solve();
        if (result!=(expected ? 10 : 20)) {
            std::cerr<<"projection mismatch at mask "<<mask<<", result "<<result<<" expected "<<expected<<'\n';
            return 1;
        }
        sat+=expected;
    }
    std::cout<<total<<' '<<sat<<'\n';
}

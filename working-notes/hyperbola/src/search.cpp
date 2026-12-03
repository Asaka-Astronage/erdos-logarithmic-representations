// Exact binary integer feasibility search. Each recursive choice is the next
// element of A, bounded above by the first sum still uncovered.
#include <array>
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <vector>
using Word = uint64_t;
using Count = unsigned long long;

template<int W> struct Search {
    using Mask = std::array<Word,W>;
    struct State { Mask points{}, one{}, two{}, three{}; };
    int n, budget, limit, found=0;
    bool all_sets;
    Count nodes=0;
    Mask valid;
    Search(int horizon,int cap,int solutions): n(horizon),budget(cap),limit(solutions),all_sets(solutions==0) {
        valid.fill(~Word(0));
        if (n%64!=63) valid.back()=(Word(1)<<(n%64+1))-1;
    }
    void visit(const State &s,int last,int red) {
        ++nodes;
        int hole=n+1;
        for(int j=0;j<W;++j) {
            Word missing=valid[j]&~s.one[j];
            if(missing) { hole=j*64+__builtin_ctzll(missing); break; }
        }
        if(hole>n) {
            std::printf("SAT %d",red);
            for(int i=0;i<=n;++i) if(s.points[i/64]>>(i%64)&1) std::printf(" %d",i);
            std::printf("\n"); std::fflush(stdout);
            ++found;
            if(!all_sets) return;
            hole=n; // continue with every optional larger element
        }
        for(int a=hole;a>last && (all_sets || found<limit);--a) {
            State t=s;
            t.points[a/64]|=Word(1)<<(a%64);
            int k=red, q=a/64, r=a%64;
            bool ok=true;
            for(int j=q;j<W;++j) {
                Word add=t.points[j-q]<<r;
                if(r && j>q) add|=t.points[j-q-1]>>(64-r);
                add&=valid[j];
                if(add&s.three[j]) {ok=false; break;}
                Word nr=add&s.two[j];
                k+=__builtin_popcountll(nr);
                if(k>budget) {ok=false; break;}
                t.three[j]|=nr;
                t.two[j]|=add&s.one[j];
                t.one[j]|=add;
            }
            if(ok) visit(t,a,k);
        }
    }
    void run() {
        State s;
        s.points[0]=3; s.one[0]=7;
        visit(s,1,0);
        std::printf("END %s %llu %d\n",found?"SAT":"UNSAT",nodes,found);
    }
};
int main(int argc,char**argv) {
    if(argc!=4) return 2;
    int n=atoi(argv[1]),b=atoi(argv[2]),k=atoi(argv[3]);
    if(n<2 || n>255 || b<0 || k<0) return 2;
    if(n<64) Search<1>(n,b,k).run();
    else if(n<128) Search<2>(n,b,k).run();
    else if(n<192) Search<3>(n,b,k).run();
    else Search<4>(n,b,k).run();
}

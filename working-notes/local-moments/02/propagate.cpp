// Propagate zero probabilities of binary events. A SAT call only visits one target.
#include <cadical.hpp>
#include <algorithm>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <set>
#include <tuple>
#include <vector>

using Event = std::pair<int,int>; // Both signed literals true, 0 denotes absent.
void clause(CaDiCaL::Solver& s, std::vector<int> lits) {
    for (int lit : lits) s.add(lit);
    s.add(0);
}

void target(CaDiCaL::Solver& s, int n, int K, int M) {
    int var = n;
    std::vector<int> indicators{n}, weights{2};
    for (int i=1; 2*i<n; ++i) {
        int v=++var;
        clause(s,{-v,i}); clause(s,{-v,n-i}); clause(s,{-i,i-n,v});
        indicators.push_back(v); weights.push_back(2);
    }
    if (n%2==0) { indicators.push_back(n/2); weights.push_back(1); }
    if (n>=M) clause(s,indicators);
    // Unary partial counts. Flags are forced whenever their threshold is attained.
    std::vector<int> prev;
    for (size_t i=0; i<indicators.size(); ++i) {
        std::vector<int> next;
        for (int d=1; d<=K+1; ++d) {
            int out=++var; next.push_back(out);
            if (!prev.empty()) clause(s,{-prev[d-1],out});
            if (d<=weights[i]) clause(s,{-indicators[i],out});
            else if (!prev.empty()) clause(s,{-indicators[i],-prev[d-weights[i]-1],out});
        }
        prev=next;
    }
    clause(s,{-prev[K]});
}

int main(int argc,char** argv) {
    if (argc!=5) return 1;
    int K=std::atoi(argv[1]), M=std::atoi(argv[2]), N=std::atoi(argv[3]);
    std::ofstream proof(argv[4]);
    std::set<Event> forbidden;
    for (int pass=1;;++pass) {
        size_t before=forbidden.size();
        for (int n=1;n<=N;++n) {
            CaDiCaL::Solver s; s.set("quiet",1);
            target(s,n,K,M);
            for (auto [a,b]:forbidden) if (std::max(std::abs(a),std::abs(b))<=n) {
                if (b) clause(s,{-a,-b}); else clause(s,{-a});
            }
            if(s.solve()==20) {proof<<n<<" 0 0\n"; std::cout<<"refuted "<<pass<<" "<<n<<" "<<forbidden.size()<<"\n"; return 0;}
            std::vector<Event> todo;
            for (int i=1;i<=n;++i) for(int a:{i,-i}) {
                if (!forbidden.count({a,0})) todo.emplace_back(a,0);
                for(int j=i+1;j<=n;++j) for (int b:{j,-j})
                    if (!forbidden.count({a,0}) && !forbidden.count({b,0}) && !forbidden.count({a,b})) todo.emplace_back(a,b);
            }
            while(!todo.empty()) {
                auto [a,b]=todo.back();
                s.assume(a); if (b) s.assume(b);
                if (s.solve()==20) {
                    todo.pop_back();
                    forbidden.emplace(a,b); proof<<n<<" "<<a<<" "<<b<<"\n";
                } else {
                    std::vector<bool> v(n+1);
                    for (int i=1;i<=n;++i) v[i]=s.val(i)>0;
                    auto holds=[&](int lit){return lit==0 || v[std::abs(lit)]==(lit>0);};
                    todo.erase(std::remove_if(todo.begin(),todo.end(),[&](Event e){return holds(e.first)&&holds(e.second);}),todo.end());
                }
            }
        }
        std::cout<<"pass "<<pass<<" events "<<forbidden.size()<<std::endl;
        if (forbidden.size()==before) return 0;
    }
}

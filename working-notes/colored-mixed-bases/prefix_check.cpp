// Fixed-horizon decision on a relaxed prefix. Directed exhaustive search with
// an optional one-new-point lookahead and deterministic disjoint prefix shards.
#include <algorithm>
#include <chrono>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
struct Checker {
    int K,g,d,T,part,parts,look,seconds;
    unsigned long long nodes=0,cubes=0,entered=0,pruned=0;
    vector<int> A{0},B{0},common{0},C,U,V;
    bool sat=false,stopped=false;
    chrono::steady_clock::time_point begin=chrono::steady_clock::now();
    Checker(int k,int h,int delta,int high,int i,int m,int l,int sec)
        : K(k),g(h),d(delta),T(high),part(i),parts(m),look(l),seconds(sec),
          C(2*high+1),U(C),V(C) {C[0]=U[0]=V[0]=1;}
    bool fits(int z,const vector<int>& own,const vector<int>& other,const vector<int>& self) const {
        if(self[2*z]>=g) return false;
        for(int a:own) if(self[z+a]>=g) return false;
        for(int b:other) if(C[z+b]>=K) return false;
        return true;
    }
    void change(int z,const vector<int>& own,const vector<int>& other,vector<int>& self,int sign) {
        self[2*z]+=sign;
        for(int a:own) self[z+a]+=sign;
        for(int b:other) C[z+b]+=sign;
    }
    // Necessary feasibility test: a missing sum n<2*t must have an old
    // partner. Check whether the other value can still be put in its color.
    bool possible(int n,int t) const {
        for(int b:B) {
            if(n-b<t) break;
            if(fits(n-b,A,B,U)) return true;
        }
        for(int a:A) {
            if(n-a<t) break;
            if(fits(n-a,B,A,V)) return true;
        }
        return false;
    }
    bool rank_ok(int t) const {
        int a=A.size(),b=B.size(),paired=min(a,b);
        if(abs(A[paired-1]-B[paired-1])>d) return false;
        return !((a>b && A[b]+d<=t) || (b>a && B[a]+d<=t));
    }
    void visit(int t,bool same) {
        if(sat || stopped) return;
        if(t==10) {
            unsigned long long id=cubes++;
            if(id%parts!=static_cast<unsigned long long>(part)) return;
            ++entered;
        }
        ++nodes;
        if((nodes&262143)==0 && chrono::steady_clock::now()-begin>chrono::seconds(seconds)) {
            stopped=true; return;
        }
        if(t>T) {sat=true;return;}
        if(look && t>=14 && (t%4==0)) {
            int to=min(T,min(2*t-1,t+look));
            for(int n=to;n>t;--n) if(!C[n] && !possible(n,t)) {
                ++pruned;return;
            }
        }
        bool allowA=fits(t,A,B,U),allowB=fits(t,B,A,V);
        bool both=allowA && allowB;
        if(both) for(int x:common) if(C[t+x]+2>K) {both=false;break;}
        if(C[t] && rank_ok(t)) visit(t+1,same);
        if(allowA) {
            change(t,A,B,U,1);A.push_back(t);
            if(rank_ok(t)) visit(t+1,false);
            if(both) {
                change(t,B,A,V,1);B.push_back(t);common.push_back(t);
                if(rank_ok(t)) visit(t+1,same);
                common.pop_back();B.pop_back();change(t,B,A,V,-1);
            }
            A.pop_back();change(t,A,B,U,-1);
        }
        if(allowB && !same) {
            change(t,B,A,V,1);B.push_back(t);
            if(rank_ok(t)) visit(t+1,false);
            B.pop_back();change(t,B,A,V,-1);
        }
    }
    void run() {
        visit(1,true);
        cout<<"{\"K\":"<<K<<",\"g\":"<<g<<",\"d\":"<<d<<",\"T\":"<<T
            <<",\"part\":"<<part<<",\"parts\":"<<parts<<",\"look\":"<<look
            <<",\"nodes\":"<<nodes<<",\"prefixes_seen\":"<<cubes<<",\"entered\":"<<entered
            <<",\"pruned\":"<<pruned<<",\"status\":\""<<(stopped?"UNKNOWN":sat?"SAT":"UNSAT")<<"\"}\n";
    }
};
int main(int argc,char** argv) {
    if(argc!=9) return 2;
    int k=atoi(argv[1]),g=atoi(argv[2]),d=atoi(argv[3]),T=atoi(argv[4]),i=atoi(argv[5]),
        m=atoi(argv[6]),l=atoi(argv[7]),s=atoi(argv[8]);
    if(k<1 || g<1 || d<0 || T<10 || i<0 || i>=m || s<1) return 2;
    Checker(k,g,d,T,i,m,l,s).run();
}

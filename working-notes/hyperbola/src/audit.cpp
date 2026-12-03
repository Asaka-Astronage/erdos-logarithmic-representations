// Independent 0/1 traversal with mutable integer counts, one decision per
// integer. No bit masks, gap jumps or endpoint propagation from search.cpp.
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <cstdint>

struct Audit {
    int n,t,seam_cap,th,den;
    bool first;
    std::array<int,205> pts{},r{},s{};
    bool small[205][205]{};
    unsigned long long nodes=0, solutions=0;
    int len=2;
    Audit(int N,int T,int K,int theta,int denominator,bool only_first):n(N),t(T),seam_cap(K),th(theta),den(denominator),first(only_first) {
        pts[0]=0; pts[1]=1; r[0]=r[1]=r[2]=1;
        s[1]=th>0;
        for(int a=0;a<=n;a++) for(int b=a;b<=n;b++)
            small[a][b]=int64_t(den)*a*b<int64_t(th)*(a+b)*(a+b);
    }
    void visit(int x,int used) {
        if(first && solutions) return;
        ++nodes;
        if(x>n) {
            ++solutions;
            std::printf("%d",used);
            for(int i=0;i<len;i++) std::printf(" %d",pts[i]);
            std::printf("\n"); return;
        }
        if(r[x]) visit(x+1,used);
        int m=0,gain=0;
        for(;m<len && pts[m]+x<=n;m++) {
            int a=pts[m],j=a+x;
            if(r[j]>=3 || (seam_cap>=0 && small[a][x] && s[j]==seam_cap)) return;
            if(r[j]==2 && ++gain+used>t) return;
        }
        if(2*x<=n && (r[2*x]>=3 || (r[2*x]==2 && ++gain+used>t))) return;
        for(int i=0;i<m;i++) {
            int a=pts[i],j=a+x; ++r[j];
            if(seam_cap>=0) s[j]+=small[a][x];
        }
        if(2*x<=n) ++r[2*x];
        pts[len++]=x;
        visit(x+1,used+gain);
        --len;
        if(2*x<=n) --r[2*x];
        for(int i=0;i<m;i++) {
            int a=pts[i],j=a+x; --r[j];
            if(seam_cap>=0) s[j]-=small[a][x];
        }
    }
};
int main(int argc,char**argv) {
    if(argc<5 || argc>7) return 2;
    Audit a(atoi(argv[1]),atoi(argv[2]),atoi(argv[3]),atoi(argv[4]),argc>=6?atoi(argv[5]):100,argc==7);
    if(a.n>200 || a.n<2 || 4*a.th>a.den || a.th<0) return 2;
    a.visit(2,0);
    std::printf("END %llu %llu\n",a.nodes,a.solutions);
}

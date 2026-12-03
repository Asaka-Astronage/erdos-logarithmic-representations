// Independent verifier. Branch on the next occupied coordinate up to the
// first hole, maintain bitsets of sums at each multiplicity threshold, and
// compute rank distances only on finished equal-cardinality pairs.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;

constexpr int limit = 512;
using Bits = bitset<2*limit+1>;

template<int cap>
bool merge_mask(array<Bits,cap>& masks, const Bits& additions) {
    if ((masks.back() & additions).any()) return false;
    for (int i=cap-1;i>0;--i) masks[i] |= masks[i-1] & additions;
    masks[0] |= additions;
    return true;
}

template<int K,int G>
struct Verifier {
    struct State { Bits a,b; array<Bits,K> cross; array<Bits,G> left,right; };
    vector<int> left,right,best_by_gap;
    int cutoff, first, rank_bound, maximum=-1;
    unsigned long long count=0, nodes=0;
    bool clipped=false;
    bool distinct=false;
    Verifier(int z,int start,int d,bool offdiag): best_by_gap(z+1,-1),cutoff(z),first(start),rank_bound(d),distinct(offdiag) {}
    void visit(const State& s, int previous, int gap) {
        ++nodes;
        if (rank_bound>=0) {
            size_t paired=min(left.size(),right.size());
            for (size_t i=0;i<paired;++i)
                if (abs(left[i]-right[i])>rank_bound) return;
            if (left.size()>paired && left[paired]+rank_bound<=previous) return;
            if (right.size()>paired && right[paired]+rank_bound<=previous) return;
        }
        while(gap<=cutoff && s.cross[0][gap]) ++gap;
        if (gap>cutoff) {clipped=true; return;}
        int endpoint=gap-1;
        if(endpoint>=first && previous<=endpoint+1 && (rank_bound<0 || left.size()==right.size())) {
            if(endpoint>maximum) { maximum=endpoint; count=0; }
            if(endpoint==maximum) ++count;
            if(left.size()==right.size()) {
                int delta=0;
                for(size_t i=0;i<left.size();++i) delta=max(delta,abs(left[i]-right[i]));
                best_by_gap[delta]=max(best_by_gap[delta],endpoint);
            }
        }
        for(int z=previous+1;z<=gap;++z) {
            // All colorings are tried, including the exchanged ones.
            for(int color=1;color<4;++color) {
                bool a=color&1,b=color&2;
                State next=s;
                if(a) {
                    next.a.set(z);
                    if(!merge_mask<G>(next.left,(distinct?s.a:next.a)<<z)) continue;
                    if(!merge_mask<K>(next.cross,s.b<<z)) continue;
                }
                if(b) {
                    next.b.set(z);
                    if(!merge_mask<G>(next.right,(distinct?s.b:next.b)<<z)) continue;
                    if(!merge_mask<K>(next.cross,next.a<<z)) continue;
                }
                if(a) left.push_back(z);
                if(b) right.push_back(z);
                visit(next,z,gap);
                if(a) left.pop_back();
                if(b) right.pop_back();
            }
        }
    }
    void run() {
        visit(State{},-1,first);
        cout<<"{\"maximum\":"<<maximum<<",\"ordered_count\":"<<count<<",\"nodes\":"<<nodes
            <<",\"clipped\":"<<(clipped?"true":"false")<<",\"by_gap\":[";
        for(size_t i=0;i<best_by_gap.size();++i) { if(i) cout<<","; cout<<best_by_gap[i]; }
        cout<<"]}\n";
    }
};
template<int G>
int choose_k(int k,int z,int start,int d,bool distinct) {
    switch(k) {
        case 1: Verifier<1,G>(z,start,d,distinct).run(); break;
        case 2: Verifier<2,G>(z,start,d,distinct).run(); break;
        case 3: Verifier<3,G>(z,start,d,distinct).run(); break;
        case 4: Verifier<4,G>(z,start,d,distinct).run(); break;
        case 12: Verifier<12,G>(z,start,d,distinct).run(); break;
        default: return 2;
    }
    return 0;
}
int main(int argc,char** argv) {
    if(argc<5 || argc>7) return 2;
    int k=atoi(argv[1]),g=atoi(argv[2]),z=atoi(argv[3]),start=atoi(argv[4]);
    if(z<1 || z>limit || start<0 || start>z) return 2;
    int d=argc>=6 ? atoi(argv[5]) : -1;
    bool distinct=argc==7 && string(argv[6])=="distinct";
    if(argc==7 && !distinct) return 2;
    switch(g) {
        case 1: return choose_k<1>(k,z,start,d,distinct);
        case 2: return choose_k<2>(k,z,start,d,distinct);
        case 3: return choose_k<3>(k,z,start,d,distinct);
        case 4: return choose_k<4>(k,z,start,d,distinct);
        case 5: return choose_k<5>(k,z,start,d,distinct);
        case 6: return choose_k<6>(k,z,start,d,distinct);
        default: return 2;
    }
}

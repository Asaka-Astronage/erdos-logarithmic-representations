// Exact integer masks for the two windows. All representations use distinct endpoints.
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;

int bits(int v) { return __builtin_popcount((unsigned)v); }
vector<int> entries(int mask, int offset = 0) {
    vector<int> result;
    while (mask) {
        int i = __builtin_ctz((unsigned)mask);
        result.push_back(i + offset);
        mask &= mask - 1;
    }
    return result;
}
void print_set(int mask, int base) {
    cout << "{";
    for (int x : entries(mask, base)) cout << " " << x;
    cout << " }";
}

void run(int L) {
    int size = 1 << L;
    vector<vector<int>> low_counts(size, vector<int>(L));
    for (int mask = 0; mask < size; ++mask) {
        auto pts = entries(mask);
        for (int a : pts) for (int b : pts)
            if (a < b && a + b >= L) ++low_counts[mask][a+b-L];
    }
    long long tested=0, forced=0, rescued=0, special=0, plateau=0, relaxed_forced=0;
    bool printed=false;
    for (int base = 0; base < size; ++base) {
        vector<int> first_reflect(L);
        for (int t = 0; t < L; ++t)
            for (int y : entries(base))
                if (y <= t) first_reflect[t] |= 1 << (t-y);
        vector<int> valid, free_cover;
        for (int x = 0; x < size; ++x) {
            int low=5, high=0;
            for (int t = 0; t < L && low; ++t) {
                int count = low_counts[x][t]+bits(x & first_reflect[t]);
                low=min(low,count);
                high=max(high,count);
            }
            if (low) free_cover.push_back(x);
            if (low && high<=4) valid.push_back(x);
        }
        if (valid.empty()) continue;
        vector<int> minimum(size,L+1), relaxed(size,L+1), witness(size);
        for (int h=0; h<size; ++h) {
            for (int x:valid) {
                int value=bits(h & x);
                if (value<minimum[h]) { minimum[h]=value; witness[h]=x; }
                if (!value) break;
            }
            for (int x:free_cover) {
                relaxed[h]=min(relaxed[h],bits(h & x));
                if (!relaxed[h]) break;
            }
        }
        for (int upper=0; upper<size; ++upper) {
            int high_mask=base|(upper<<L);
            auto ys=entries(high_mask,L);
            vector<int> u(6*L);
            for (int y:ys) for (int z:ys) if(y<z) ++u[y+z];
            int peak=*max_element(u.begin(),u.end());
            if (peak>4) continue;
            for (int n=2*L; n<4*L; ++n) {
                if(u[n]!=2) continue;
                int h=0;
                for(int y:ys) if (0<=n-y && n-y<L) h|=1<<(n-y);
                ++tested;
                if (relaxed[h]>=3) ++relaxed_forced;
                if (minimum[h]<3) continue;
                ++forced;
                if (!printed && L==6) {
                    cout<<"witness L="<<L<<" n="<<n<<" Y=";
                    print_set(high_mask,L);
                    cout<<" H="; print_set(h,0);
                    cout<<" minimum="<<minimum[h]<<" cover_only_min="<<relaxed[h]<<" X=";
                    print_set(witness[h],0);
                    cout<<" first_feasible="<<valid.size()<<" high_peak="<<peak<<"\n";
                    printed=true;
                }
                if (relaxed[h]>=3) continue;
                ++rescued;
                if (peak<=2) ++special;
                // Both original high pairs survive when the cut increases by at least L/8.
                int lo=n;
                for(int y:ys) if(y<n-y && n-y<3*L && (high_mask & (1<<(n-y-L)))) lo=min(lo,y);
                bool stable=(lo-L)*8>=L && (n/2-L)*8>=L;
                if (stable) ++plateau;
            }
        }
    }
    cout<<"all L="<<L<<" tested="<<tested<<" forced="<<forced
        <<" cover_only_forced="<<relaxed_forced<<" upper_essential="<<rescued
        <<" upper_essential_Ypeak2="<<special<<" upper_essential_stable="<<plateau<<"\n";
}
int main(int argc,char**argv) {
    int last=argc==2?atoi(argv[1]):9;
    if(last<4 || last>12) return 2;
    for(int L=4; L<=last; ++L) run(L);
}

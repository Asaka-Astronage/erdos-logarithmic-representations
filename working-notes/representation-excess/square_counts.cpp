// Exact ordered sum counts using an NTT. The coefficient at each position
// is at most the size of the set, hence the single modulus recovers it.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>

constexpr int mod = 998244353;

int power(long long base, int exponent) {
    long long result = 1;
    while (exponent) {
        if (exponent & 1) result = result*base%mod;
        base = base*base%mod;
        exponent >>= 1;
    }
    return int(result);
}

void transform(std::vector<int>& values, bool inverse) {
    const int n = values.size();
    for (int i=1,j=0; i<n; ++i) {
        int bit=n>>1;
        while (j&bit) { j^=bit; bit>>=1; }
        j^=bit;
        if (i<j) std::swap(values[i],values[j]);
    }
    for (int length=2; length<=n; length*=2) {
        int root=power(3,(mod-1)/length);
        if (inverse) root=power(root,mod-2);
        for (int start=0; start<n; start+=length) {
            long long phase=1;
            for (int j=start; j<start+length/2; ++j) {
                int left=values[j], right=int(phase*values[j+length/2]%mod);
                int sum=left+right, diff=left-right;
                values[j]=sum<mod?sum:sum-mod;
                values[j+length/2]=diff<0?diff+mod:diff;
                phase=phase*root%mod;
            }
        }
    }
    if (inverse) {
        const long long factor=power(n,mod-2);
        for (auto& x:values) x=int(factor*x%mod);
    }
}

int main() {
    std::ios::sync_with_stdio(false);
    int bound, x;
    if (!(std::cin>>bound) || bound<1 || bound>4'000'000) return 1;
    int n=1;
    while (n<=2*bound) n*=2;
    std::vector<int> values(n);
    while (std::cin>>x) {
        if (x<0 || x>bound || values[x]) return 2;
        values[x]=1;
    }
    transform(values,false);
    for (auto& v:values) v=int(static_cast<long long>(v)*v%mod);
    transform(values,true);
    static_assert(sizeof(int)==4);
    std::cout.write(reinterpret_cast<const char*>(values.data()),(bound+1)*sizeof(int));
}

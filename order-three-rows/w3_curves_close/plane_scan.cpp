// Enumerate representatives modulo swapping flags, retaining exactly Y=Z.
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

struct Point { int y, diff; };
using Flags = std::array<std::vector<Point>, 6>;
using Bucket = std::vector<std::vector<int>>;

int residue(long long x, int p) {
    x %= p;
    return static_cast<int>(x < 0 ? x+p : x);
}

void scan(int p) {
    if (p < 7 || p > 12000) throw std::runtime_error("prime outside scan range");
    for (int i=2; i*i<=p; ++i)
        if (p%i==0) throw std::runtime_error("composite modulus");
    const int coeff[][4] = {{1,4,25,0},{-6,9,0,1},{15,36,-9,3}};
    Flags colors;
    std::array<Bucket,6> by_difference;
    for (auto &b : by_difference) b.resize(p);
    for (int i=0; i<6; ++i) {
        auto &c = coeff[i%3];
        for (int t=0; t<p; ++t) {
            int y=residue(1LL*c[0]*t*t,p);
            int z=residue(((1LL*c[1]*t+c[2])*t+c[3])*t,p);
            if (i>=3) std::swap(y,z);
            int diff=residue(y-z,p);
            colors[i].push_back({y,diff});
            by_difference[i][diff].push_back(t);
        }
    }
    std::vector<uint64_t> hits((size_t(p)*p+63)/64);
    auto visit = [&](int i, int j, int k) {
        for (int t=0; t<p; ++t) {
            const auto a=colors[i][t];
            for (int w=(i==j ? t : 0); w<p; ++w) {
                const auto b=colors[j][w];
                int required=p-a.diff-b.diff;
                if (required<0) required+=p;
                if (required==p) required=0;
                for (int r : by_difference[k][required]) {
                    int x=t+w+r;
                    if (x>=p) x-=p;
                    if (x>=p) x-=p;
                    int y=a.y+b.y+colors[k][r].y;
                    if (y>=p) y-=p;
                    if (y>=p) y-=p;
                    size_t h=size_t(x)*p+y;
                    hits[h>>6] |= uint64_t(1)<<(h&63);
                }
            }
        }
    };
    auto count_holes = [&]() {
        long long holes=1LL*p*p;
        for (auto h : hits) holes-=__builtin_popcountll(h);
        return holes;
    };
    for (int i=0;i<3;++i)
        for (int j=i;j<3;++j)
            for (int k=j;k<3;++k) visit(i,j,k);
    auto old=count_holes();
    for (int i=0;i<3;++i)
        for (int j=i;j<3;++j)
            for (int k=3;k<6;++k) visit(i,j,k);
    auto holes=count_holes();
    std::cout << p << ' ' << 1LL*p*p << ' ' << old << ' ' << holes;
    for (size_t h=0; holes && h<size_t(p)*p; ++h) {
        if (!(hits[h>>6] & (uint64_t(1)<<(h&63)))) {
            std::cout << " (" << h/p << ',' << h%p << ',' << h%p << ')';
            if (--holes==0) break;
        }
    }
    std::cout << std::endl;
}
int main(int argc, char **argv) {
    for (int i=1;i<argc;++i) scan(std::stoi(argv[i]));
}

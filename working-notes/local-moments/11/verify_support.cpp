// Generate forbidden pairs and triples from coincident unordered sums directly.
// In each search branch, visit candidate residues from greatest to least.
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <utility>
#include <vector>

using Mask = __uint128_t;
Mask bit(int i) { return Mask(1) << i; }
int size(Mask a) {
    return __builtin_popcountll(uint64_t(a)) + __builtin_popcountll(uint64_t(a >> 64));
}
int largest(Mask a) {
    uint64_t high = uint64_t(a >> 64);
    return high ? 127 - __builtin_clzll(high) : 63 - __builtin_clzll(uint64_t(a));
}

struct Search {
    int m, k;
    std::array<Mask, 128> pairs{};
    Mask third[128][128]{};

    void constraints() {
        std::vector<std::vector<Mask>> sums(m);
        for (int i = 0; i < m; ++i)
            for (int j = i; j < m; ++j)
                sums[(i+j)%m].push_back((bit(i)|bit(j)) & ~Mask(1));
        for (auto const& row : sums) {
            for (size_t i = 0; i < row.size(); ++i) {
                for (size_t j = 0; j < i; ++j) {
                    Mask u = row[i] | row[j];
                    if (size(u) > 3) continue;
                    std::array<int,3> v{};
                    int n = 0;
                    while (u) {
                        v[n++] = largest(u);
                        u ^= bit(v[n-1]);
                    }
                    if (n == 2) {
                        pairs[v[0]] |= bit(v[1]);
                        pairs[v[1]] |= bit(v[0]);
                    } else if (n == 3) {
                        for (int a : v) for (int b : v) if (a != b)
                            third[a][b] |= bit(v[0]+v[1]+v[2]-a-b);
                    } else {
                        std::abort();
                    }
                }
            }
        }
    }

    void visit(Mask chosen, Mask candidates, int need) {
        if (!need) {
            std::cout << "0";
            while (chosen) {
                int a = largest(chosen);
                std::cout << ' ' << a;
                chosen ^= bit(a);
            }
            std::cout << '\n';
            return;
        }
        while (size(candidates) >= need) {
            int i = largest(candidates);
            candidates ^= bit(i);
            Mask excluded = pairs[i];
            for (Mask old=chosen; old; ) {
                int j = largest(old);
                old ^= bit(j);
                excluded |= third[i][j];
            }
            visit(chosen|bit(i), candidates & ~excluded, need-1);
        }
    }
};

int main(int argc, char** argv) {
    if (argc != 2) return 1;
    int m = std::atoi(argv[1]);
    if (m != 91 && m != 105) return 1;
    Search search{m,m==91?13:14};
    search.constraints();
    Mask nonunits=0;
    for (int i=1; i<m; ++i)
        if (std::gcd(i,m)>1) nonunits |= bit(i);
    search.visit(bit(1), (bit(m)-4) & ~search.pairs[1],search.k-2);
    search.visit(0, nonunits,search.k-1);
}

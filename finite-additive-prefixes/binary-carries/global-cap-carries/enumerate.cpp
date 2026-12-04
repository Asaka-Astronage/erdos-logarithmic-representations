// Count feasible subsets in ascending order. Arguments: K N s [p].
// s=-1 removes the carry limit. p=-1 applies it to every covered target.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

struct Search {
    int cap, end;
    std::vector<int> points{0}, counts, eligible;
    std::vector<std::vector<bool>> good;
    std::uint64_t solutions = 0;

    Search(int K, int N, int s, int p)
        : cap(K), end(N), counts(2*N+1), eligible(2*N+1),
          good(N+1, std::vector<bool>(N+1)) {
        counts[0] = eligible[0] = 1;
        for (int b = 1; b <= N; ++b) {
            for (int a = 0; a <= b; ++a) {
                int carry = 0, run = 0, longest = 0;
                for (int x = a, y = b; x || y || carry; x >>= 1, y >>= 1) {
                    carry = ((x & 1) + (y & 1) + carry) >> 1;
                    run = carry ? run + 1 : 0;
                    longest = std::max(longest, run);
                }
                good[b][a] = s < 0 || longest <= s ||
                    (p >= 0 && std::popcount(unsigned(a+b)) > p);
            }
        }
    }

    void count(int b) {
        if (b > end) {
            ++solutions;
            return;
        }
        if (eligible[b]) count(b+1);
        if (counts[2*b] + 1 > cap) return;
        for (int a : points) if (counts[a+b] + 2 > cap) return;
        for (int a : points) {
            counts[a+b] += 2;
            eligible[a+b] += good[b][a];
        }
        ++counts[2*b];
        eligible[2*b] += good[b][b];
        points.push_back(b);
        count(b+1);
        points.pop_back();
        --counts[2*b];
        eligible[2*b] -= good[b][b];
        for (int a : points) {
            counts[a+b] -= 2;
            eligible[a+b] -= good[b][a];
        }
    }
};
int main(int argc, char** argv) {
    if (argc != 5) return 2;
    int cap = std::stoi(argv[1]), end = std::stoi(argv[2]);
    if (cap < 1 || end < 1) return 2;
    Search search(cap, end, std::stoi(argv[3]), std::stoi(argv[4]));
    search.count(1);
    std::cout << search.solutions << '\n';
}

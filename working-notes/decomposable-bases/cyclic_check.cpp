// Enumerate cyclic bases of order two modulo 27 up to a normalization.
// Compile with c++ -O2 -std=c++17 cyclic_check.cpp -o scratch/cyclic_check.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>

constexpr int modulus = 27;
using Counts = std::array<int, modulus>;
struct Result {
    std::uint64_t count = 0;
    int defects = modulus + 1;
    std::vector<int> witness;
};
std::array<Result, 17> results;
std::vector<int> points{0, 1};
Counts off_diagonal{};
Counts diagonal{};

void extend(int first) {
    const auto size = points.size();
    if (size >= 7) {
        int errors = 0;
        bool covered = true;
        for (int i = 0; i < modulus; ++i) {
            if (!off_diagonal[i] && !diagonal[i]) {
                covered = false;
                break;
            }
            errors += off_diagonal[i] != 1 && off_diagonal[i] != 4;
        }
        if (covered) {
            auto& result = results[size];
            ++result.count;
            if (errors < result.defects) {
                result.defects = errors;
                result.witness = points;
            }
        }
    }

    for (int next = first; next < modulus; ++next) {
        bool feasible = true;
        for (const int point : points) {
            if (off_diagonal[(point + next) % modulus] == 4) {
                feasible = false;
                break;
            }
        }
        if (!feasible) continue;
        for (const int point : points) ++off_diagonal[(point + next) % modulus];
        ++diagonal[(2 * next) % modulus];
        points.push_back(next);
        extend(next + 1);
        points.pop_back();
        --diagonal[(2 * next) % modulus];
        for (const int point : points) --off_diagonal[(point + next) % modulus];
    }
}

int main() {
    off_diagonal[1] = 1;
    diagonal[0] = diagonal[2] = 1;
    extend(2);
    std::cout << "order 27, normalized by {0,1} subset; size count min_off_endpoint witness\n";
    for (std::size_t k = 0; k < results.size(); ++k) {
        const auto& result = results[k];
        if (!result.count) continue;
        std::cout << k << " " << result.count << " " << result.defects;
        for (const int value : result.witness) std::cout << " " << value;
        std::cout << "\n";
    }
}

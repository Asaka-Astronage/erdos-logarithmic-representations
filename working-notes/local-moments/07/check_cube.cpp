// Input: target n, number of terms, then (monomial bitmask, signed integer) pairs.
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
using Int = __int128_t;

Int number(const std::string& s) {
    Int v = 0;
    auto digits = s.substr(s[0] == '-' ? 1 : 0);
    if (digits.empty()) std::abort();
    for (char c : digits) {
        if (c < '0' || c > '9' || v > (Int(1) << 110)) std::abort();
        v = 10 * v + (c - '0');
    }
    return s[0] == '-' ? -v : v;
}
std::uint32_t reverse_bits(std::uint32_t x) {
    x = ((x & 0x55555555) << 1) | ((x >> 1) & 0x55555555);
    x = ((x & 0x33333333) << 2) | ((x >> 2) & 0x33333333);
    x = ((x & 0x0f0f0f0f) << 4) | ((x >> 4) & 0x0f0f0f0f);
    return __builtin_bswap32(x);
}
int main() {
    std::uint64_t checked = 0, total = 0;
    unsigned n, count;
    while (std::cin >> n >> count) {
        if (n < 1 || n > 24 || count > 3000) return 2;
        unsigned size = 1u << n;
        std::vector<Int> values(size);
        Int budget = 0;
        for (unsigned k = 0; k < count; ++k) {
            unsigned mask;
            std::string coefficient;
            if (!(std::cin >> mask >> coefficient) || mask >= size || __builtin_popcount(mask) > 3) return 3;
            Int w = number(coefficient);
            budget += w < 0 ? -w : w;
            if (budget >= (Int(1) << 120)) return 4;
            values[mask] += w;
        }
        // At every intermediate step the sum is over a subset of the coefficients.
        for (unsigned bit = 1; bit < size; bit <<= 1) {
            for (unsigned start = 0; start < size; start += 2 * bit) {
                for (unsigned k = start; k < start + bit; ++k) values[k + bit] += values[k];
            }
        }
        std::uint64_t row_count = 0;
        for (unsigned mask = 0; mask < size; ++mask) {
            std::uint32_t points = 1u | (mask << 1);
            auto mirror = reverse_bits(points) >> (31-n);
            auto r = __builtin_popcount(points & mirror);
            if (r > 3 || (n >= 9 && r == 0)) continue;
            if (values[mask] < 0) {
                std::cerr << "negative row " << n << " at mask " << mask << "\n";
                return 1;
            }
            ++row_count;
        }
        checked += row_count;
        total += size;
    }
    std::cout << "unconditioned cubic rows: " << checked << " allowed atoms of " << total << " Boolean assignments\n";
}

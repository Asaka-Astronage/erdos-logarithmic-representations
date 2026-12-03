#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using Mask = uint64_t;

struct Type {
    bool sidon = true;
    bool weak = true;
    unsigned self_cap = 0;
    unsigned difference_cap = 0;
};

Type inspect(Mask a, int width) {
    Type t;
    for (int s = 0; s <= 2 * (width - 1); ++s) {
        unsigned non_diagonal = 0;
        for (int i = std::max(0, s - width + 1); 2 * i < s; ++i)
            non_diagonal += ((a >> i) & (a >> (s - i))) & 1;
        unsigned all = non_diagonal + ((s % 2 == 0) && ((a >> (s / 2)) & 1));
        t.weak &= non_diagonal <= 1;
        t.sidon &= all <= 1;
        t.self_cap = std::max(t.self_cap, all);
    }
    for (int h = 1; h < width; ++h)
        t.difference_cap = std::max(t.difference_cap, static_cast<unsigned>(__builtin_popcountll(a & (a >> h))));
    return t;
}

int main(int argc, char **argv) {
    int width = argc == 2 ? std::atoi(argv[1]) : 9;
    if (width < 1 || width > 18) return 2;
    Mask limit = Mask(1) << width;
    std::vector<Type> types(limit);
    uint64_t local_classes = 0;
    for (Mask a = 0; a < limit; ++a) {
        types[a] = inspect(a, width);
        if (types[a].weak && types[a].difference_cap > 2) return 3;
        if (types[a].sidon && types[a].difference_cap > 1) return 4;
        if (types[a].self_cap > 3) continue;
        for (int t = 1; t < width; ++t) {
            Mask starts = a & (a >> t);
            Mask parity[2] = {};
            for (int s = 0; s < width; ++s)
                parity[(s / t) % 2] |= starts & (Mask(1) << s);
            for (Mask group : parity) {
                // group is contained in a, so its classification is already available.
                if (!types[group].weak || (types[a].self_cap <= 2 && !types[group].sidon)) return 5;
                ++local_classes;
            }
        }
    }
    uint64_t admissible[4] = {}, checks = 0, pairs = 0;
    for (Mask a = 0; a < limit; ++a) {
        for (Mask b = 0; b <= a; ++b) {
            ++pairs;
            Mask one = 0, two = 0, three = 0, bits = b;
            while (bits) {
                int j = __builtin_ctzll(bits);
                Mask ys = a << j;
                if (ys & three) break;
                three |= ys & two;
                two |= ys & one;
                one |= ys;
                bits &= bits - 1;
            }
            if (bits) continue;
            int k = three ? 3 : two ? 2 : one ? 1 : 0;
            ++admissible[k];
            for (int t = 1 - width; t < width; ++t) {
                Mask fiber = a & (t < 0 ? (b << -t) : (b >> t));
                if (!types[fiber].weak || (k <= 2 && !types[fiber].sidon)) return 6;
                if (k <= 1 && __builtin_popcountll(fiber) > 1) return 7;
                ++checks;
            }
        }
    }
    std::cout << "{\"width\":" << width << ",\"pairs_up_to_swap\":" << pairs
              << ",\"fixed_displacement_fibers\":" << checks << ",\"local_classes\":" << local_classes
              << ",\"cross_exact_0_to_3\":[" << admissible[0] << ',' << admissible[1]
              << ',' << admissible[2] << ',' << admissible[3] << "]}\n";
}

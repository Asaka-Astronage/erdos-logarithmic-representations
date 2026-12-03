#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

using I = std::int64_t;

int main(int argc, char** argv) {
    if (argc != 2 && argc != 3) return 1;
    std::ifstream source(argv[1]);
    I cutoff, count;
    if (!(source >> cutoff >> count) || cutoff != 174305788 || count != 61471) return 2;
    const I q = 25, s = 65541, N = I(1) << 32, low_end = 5*s;
    const std::vector<I> digits = {0, 1, 3, 5, 6, 8, 14, 18};
    const std::vector<I> added = {904,913,894,2809,834,2124,1738,2140,94,2130,
                                  949,9,80,1719,2531,15,376,7696,4,76,7,212};
    const bool repair = argc == 3;
    const bool trim = repair && std::string(argv[2]) == "trim";
    std::vector<I> points, early, shifted;
    I x, read = 0;
    while (source >> x) {
        ++read;
        for (I d : digits) {
            I a = q*x+d;
            if (a < 2*s) early.push_back(a);
            if (a+s < N) shifted.push_back(a+s);
        }
    }
    if (read != count) return 3;
    points = shifted;
    points.insert(points.end(), early.begin(), early.end());
    if (repair) points.insert(points.end(), added.begin(), added.end());
    std::sort(points.begin(), points.end());
    points.erase(std::unique(points.begin(), points.end()), points.end());
    size_t right = 0, max_window = 0;
    I witness = 0;
    for (size_t i = 0; i < points.size(); ++i) {
        I a = points[i];
        while (right < points.size()) {
            auto gap = static_cast<std::uint64_t>(points[right]-a);
            if (gap*gap > static_cast<std::uint64_t>(a)) break;
            ++right;
        }
        if (right-i > max_window) {
            max_window = right-i;
            witness = a;
        }
    }
    std::vector<int> raw(low_end), balanced(low_end);
    for (size_t j = 0; j < points.size() && points[j] < low_end; ++j) {
        I b = points[j];
        for (size_t i = 0; i <= j && points[i]+b < low_end; ++i) {
            I a = points[i], n = a+b;
            ++raw[n];
            if (a*a > n) ++balanced[n];
        }
    }
    if (trim) {
        // Preserve every initially covered balanced sum below 2*s. Larger sums
        // are all represented by shifted+shifted, whose points are protected.
        std::vector<bool> removed(low_end);
        std::vector<std::pair<int,I>> candidates;
        const int cap = 142;
        auto partners = [&](I a, auto visit) {
            for (I b : points) {
                I n = a+b;
                if (n >= low_end) break;
                if (!removed[b]) visit(b,n,std::min(a,b)*std::min(a,b)>n);
            }
        };
        for (I a : early) {
            if (std::binary_search(shifted.begin(), shifted.end(), a)) continue;
            int score = 0;
            partners(a, [&](I, I n, bool bal) {
                if (bal && n>=65536 && balanced[n]>cap) ++score;
            });
            if (score) candidates.emplace_back(-score, a);
        }
        std::sort(candidates.begin(), candidates.end());
        std::cout << "removed";
        for (auto [unused, a] : candidates) {
            bool helps = false, private_sum = false;
            partners(a, [&](I, I n, bool bal) {
                if (!bal) return;
                if (n<2*s && balanced[n]==1) private_sum = true;
                if (n>=65536 && balanced[n]>cap) helps = true;
            });
            if (!helps || private_sum) continue;
            partners(a, [&](I, I n, bool bal) {
                --raw[n];
                if (bal) --balanced[n];
            });
            removed[a] = true;
            std::cout << ' ' << a;
        }
        std::cout << '\n';
        points.erase(std::remove_if(points.begin(), points.end(), [&](I a) {
            return a < low_end && removed[a];
        }), points.end());
    }
    std::cout << "points " << points.size() << " pretrim_window " << max_window << " at " << witness << "\n";
    const std::vector<I> ends = {4, 16, 256, 65536, 2*s, low_end};
    for (size_t j = 1; j < ends.size(); ++j) {
        I lo = ends[j-1], hi = ends[j], holes = 0, unbalanced = 0;
        int raw_peak = 0, bal_peak = 0;
        for (I n = lo; n < hi; ++n) {
            holes += raw[n] == 0;
            unbalanced += balanced[n] == 0;
            raw_peak = std::max(raw_peak, raw[n]);
            bal_peak = std::max(bal_peak, balanced[n]);
        }
        std::cout << "range " << lo << ' ' << hi << " ordinary_holes " << holes
                  << " balanced_holes " << unbalanced << " unordered_peaks "
                  << raw_peak << ' ' << bal_peak << "\n";
    }
    std::cout << "balanced_missing";
    for (I n = 4; n < low_end; ++n) if (!balanced[n]) std::cout << ' ' << n;
    std::cout << '\n';
}

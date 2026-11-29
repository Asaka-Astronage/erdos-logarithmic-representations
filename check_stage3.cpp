// c++ -std=c++17 -O2 check_stage3.cpp -o .build/check_stage3
// .build/check_stage3
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <vector>

using Point = std::array<int, 3>;
using Set = std::set<Point>;

int mod(int x, int p) {
    int r = x % p;
    return r < 0 ? r + p : r;
}

struct CubicField {
    int p, a, b;  // theta^3 + a theta + b = 0

    explicit CubicField(int characteristic) : p(characteristic), a(0), b(1) {
        for (a = 0; a < p; ++a) {
            for (b = 1; b < p; ++b) {
                bool root = false;
                for (int t = 0; t < p; ++t)
                    root |= (t*t*t + a*t + b) % p == 0;
                if (!root) return;
            }
        }
        throw std::logic_error("irreducible cubic missing");
    }

    Point mul(Point u, Point v) const {
        std::array<int, 5> c{};
        for (int i = 0; i < 3; ++i)
            for (int j = 0; j < 3; ++j) c[i+j] += u[i]*v[j];
        for (int k = 4; k >= 3; --k) {
            int h = mod(c[k], p);
            c[k-2] -= a*h;
            c[k-3] -= b*h;
        }
        return {mod(c[0], p), mod(c[1], p), mod(c[2], p)};
    }

    Point power(Point u, int n) const {
        Point v{1,0,0};
        while (n) {
            if (n % 2) v = mul(v,u);
            u = mul(u,u);
            n /= 2;
        }
        return v;
    }
};

std::array<Set, 6> candidates(int p) {
    CubicField f(p);
    std::array<Set, 6> sets;
    for (int t = 0; t < p; ++t) {
        Point m{t, t*t % p, t*t*t % p};
        sets[0].insert(m);
        for (int w = 1; w <= 3; ++w) {
            Point weighted{w*t % p, w*m[1] % p, w*m[2] % p};
            sets[1].insert(weighted);
            if (w == 2) weighted[0] = (weighted[0]+1) % p;
            if (w == 3) weighted[2] = (weighted[2]+1) % p;
            sets[2].insert(weighted);
        }
        for (int k = 0; k < 3; ++k)
            sets[3].insert({m[k], m[(k+1)%3], m[(k+2)%3]});

        Point v = f.power({t,1,0}, p*p*p-2);
        if (f.mul(v,{t,1,0}) != Point{1,0,0})
            throw std::logic_error("inverse check failed");
        Point initial = v;
        sets[4].insert(v);
        for (int k = 0; k < 3; ++k) {
            sets[5].insert(v);
            v = f.power(v,p);
        }
        if (v != initial) throw std::logic_error("Frobenius check failed");
    }
    return sets;
}

struct Stats { int covered, maximum; };

Stats count(int p, const Set& set) {
    std::vector<Point> pts(set.begin(), set.end());
    const int n = static_cast<int>(pts.size());
    std::vector<int> reps(p*p*p);
    auto wrap = [p](int x) { return x < p ? x : x-p; };
    for (int i = 0; i < n; ++i) {
        for (int j = i; j < n; ++j) {
            Point s{};
            for (int d = 0; d < 3; ++d) s[d] = wrap(pts[i][d]+pts[j][d]);
            for (int k = j; k < n; ++k) {
                int x = wrap(s[0]+pts[k][0]);
                int y = wrap(s[1]+pts[k][1]);
                int z = wrap(s[2]+pts[k][2]);
                int weight = i == k ? 1 : (i == j || j == k ? 3 : 6);
                reps[(x*p+y)*p+z] += weight;
            }
        }
    }
    if (std::accumulate(reps.begin(),reps.end(),std::int64_t{0}) != std::int64_t(n)*n*n)
        throw std::logic_error("ordered triple count failed");
    if (p <= 11) {
        std::vector<int> direct(p*p*p);
        for (const auto& a : pts) for (const auto& b : pts) for (const auto& c : pts) {
            int x = (a[0]+b[0]+c[0]) % p;
            int y = (a[1]+b[1]+c[1]) % p;
            int z = (a[2]+b[2]+c[2]) % p;
            ++direct[(x*p+y)*p+z];
        }
        if (direct != reps) throw std::logic_error("direct enumeration disagrees");
    }
    return {int(reps.size()-std::count(reps.begin(),reps.end(),0)),
            *std::max_element(reps.begin(),reps.end())};
}

int main() {
    std::cout << "| 素数 | 通常 | 重み 1,2,3 | 重み＋移動 | 座標巡回 | 逆元一本 | 逆元・共役 |\n"
              << "|---:|---:|---:|---:|---:|---:|---:|\n";
    for (int p = 7; p <= 101; ++p) {
        bool prime = true;
        for (int d = 2; d*d <= p; ++d) prime &= p % d != 0;
        if (!prime) continue;
        std::cout << "| " << p;
        const auto sets = candidates(p);
        for (int i = 0; i < int(sets.size()); ++i) {
            auto result = count(p,sets[i]);
            if (i == 0 && (result.covered != p*(p+1)*(p+2)/6 || result.maximum != 6))
                throw std::logic_error("Newton identity check failed");
            if (i == 4) {
                int excess = p-8-result.maximum;
                if (excess > 0 && excess*excess > 4*p)
                    throw std::logic_error("inverse-line lower bound failed");
            }
            std::cout << " | " << p*p*p-result.covered << " / " << result.maximum;
        }
        std::cout << " |\n";
    }
}

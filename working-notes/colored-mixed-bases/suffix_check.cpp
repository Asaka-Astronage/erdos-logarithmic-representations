// A fixed prefix is read from stdin as two lists, each preceded by its size.
// DFS tries all membership decisions, with ordinary integer sum multiplicities.
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <vector>

struct Suffix {
    int last, cut, radius, lower;
    std::vector<int> a, b, mixed, self_a, self_b, prescribed;
    unsigned long long nodes = 0, budget = 0;
    bool stopped = false;
    bool profile = false, clipped = false, stages = false;
    int greatest = -1, best = -1;
    std::vector<int> best_a, best_b, free_a, free_b;

    Suffix(int t, int p, int r, int lo)
        : last(t), cut(p), radius(r), lower(lo), mixed(2*t+1), self_a(mixed),
          self_b(mixed), prescribed(p+1) {}

    bool change(int t, int mask, int sign) {
        bool valid = true;
        auto add = [&](std::vector<int>& v, int n, int maximum) {
            v[n] += sign;
            if (v[n] > maximum) valid = false;
        };
        if (mask & 1) {
            for (int x : a) add(self_a, x+t, 3);
            add(self_a, 2*t, 3);
            for (int y : b) add(mixed, t+y, 2);
        }
        if (mask & 2) {
            for (int y : b) add(self_b, y+t, 3);
            add(self_b, 2*t, 3);
            for (int x : a) add(mixed, x+t, 2);
        }
        if (mask == 3) add(mixed, 2*t, 2);
        return valid;
    }

    bool enough(const std::vector<int>& side, int floor, int ceiling, int required_radius) const {
        if (required_radius < 0) return true;
        int isolated = 0;
        for (std::size_t i=0; i<side.size(); ++i) {
            if (side[i] > ceiling) break;
            if (side[i] >= floor && (i == 0 || side[i]-side[i-1] > required_radius)
                    && (i+1 == side.size() || side[i+1]-side[i] > required_radius)) {
                if (++isolated == 2) return true;
            }
        }
        return isolated >= 2;
    }

    bool stage_ok(int x, int h) const {
        int floor = std::max(1,x/8);
        return enough(a,floor,x,h) && enough(b,floor,x,h);
    }

    bool dfs(int t) {
        if (stopped) return false;
        if (t > cut) {
            if (budget && nodes >= budget) { stopped=true; return false; }
            ++nodes;
        }
        if (profile && t > cut) {
            int target = t-1;
            if (target > greatest) {
                greatest=target;
                free_a=a;
                free_b=b;
            }
            if (target > best && stage_ok(target,radius)
                    && (!stages || (stage_ok(target/4,1) && stage_ok(target/2,2)))) {
                best=target;
                best_a=a;
                best_b=b;
            }
        }
        if (t > last) {
            if (profile) { clipped=true; return false; }
            return enough(a, lower, last, radius) && enough(b, lower, last, radius);
        }
        int first = t <= cut ? prescribed[t] : 0;
        int stop = t <= cut ? first+1 : 4;
        for (int mask=first; mask<stop; ++mask) {
            if (change(t, mask, 1) && mixed[t]) {
                if (mask & 1) a.push_back(t);
                if (mask & 2) b.push_back(t);
                if (dfs(t+1)) return true;
                if (mask & 1) a.pop_back();
                if (mask & 2) b.pop_back();
            }
            change(t, mask, -1);
        }
        return false;
    }
};

int main(int argc, char** argv) {
    if (argc < 5 || argc > 7) return 2;
    int t=std::atoi(argv[1]), p=std::atoi(argv[2]), r=std::atoi(argv[3]), low=std::atoi(argv[4]);
    if (p < 0 || t <= p || low < 0 || low > t || r < -1) return 2;
    Suffix search(t, p, r, low);
    if (argc>=6) {
        std::string mode=argv[5];
        if (mode!="profile" && mode!="stages") return 2;
        search.profile=true;
        search.stages=(mode=="stages");
    }
    if (argc==7) search.budget=std::strtoull(argv[6],nullptr,10);
    for (int color : {1, 2}) {
        int size;
        if (!(std::cin >> size) || size < 0) return 2;
        for (int i=0; i<size; ++i) {
            int point;
            if (!(std::cin >> point) || point < 0 || point > t+1) return 2;
            if (point <= p) search.prescribed[point] |= color;
        }
    }
    bool sat=search.dfs(0);
    if (search.profile) {
        auto output = [](const std::vector<int>& v) {
            std::cout << "[";
            for (std::size_t i=0; i<v.size(); ++i) std::cout << (i?",":"") << v[i];
            std::cout << "]";
        };
        std::cout << "{\"greatest_T\":" << search.greatest << ",\"isolated_T\":" << search.best
                  << ",\"nodes\":" << search.nodes << ",\"clipped\":" << (search.clipped?"true":"false")
                  << ",\"stopped\":" << (search.stopped?"true":"false")
                  << ",\"A\":"; output(search.best_a); std::cout << ",\"B\":"; output(search.best_b);
        std::cout << ",\"free_A\":"; output(search.free_a); std::cout << ",\"free_B\":"; output(search.free_b);
        std::cout << "}\n"; return 0;
    }
    std::cout << "{\"status\":\"" << (sat?"SAT":"UNSAT") << "\",\"nodes\":" << search.nodes << "}\n";
}

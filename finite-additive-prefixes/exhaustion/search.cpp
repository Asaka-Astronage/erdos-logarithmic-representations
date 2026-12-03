#include <algorithm>
#include <chrono>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
using Clock = std::chrono::steady_clock;

int cap, limit, start;
int shard_count = 1, shard = 0, floor_N = -1;
constexpr size_t split_depth = 8;
bool global_cap, reverse_order;
std::vector<int> selected, reps;
std::vector<std::vector<int>> witnesses;
std::vector<unsigned long long> levels;
unsigned long long nodes = 0, split_index = 0;
int best = -1, max_degree = -1;
size_t max_cardinality = 0;
bool stopped = false, reached = false;
Clock::time_point deadline;

void visit(int last, int gap, int excess) {
    if (selected.size() == split_depth && split_index++ % shard_count != shard) return;
    if (shard == 0 || selected.size() >= split_depth) {
        ++nodes;
        ++levels[selected.size()];
        max_degree = std::max(last, max_degree);
        max_cardinality = std::max(selected.size(), max_cardinality);
        if (gap - 1 > best) {
            best = gap - 1;
            witnesses.clear();
        }
        if (gap - 1 == best) witnesses.push_back(selected);
    }
    if (gap > limit) { reached = true; return; }
    if ((nodes & 65535) == 0 && Clock::now() >= deadline) stopped = true;
    if (stopped) return;
    for (int offset = 0; offset < gap - last; ++offset) {
        int x = reverse_order ? gap - offset : last + 1 + offset;
        // All sums below x are already fixed. Before start they are unconstrained
        // in local mode. In global mode all existing sums obey the cap.
        bool allowed = !global_cap || cap >= 2 || selected.empty();
        int next_excess = excess;
        int required = global_cap ? 2 * limit : floor_N < 0 ? -1 : std::max(best, floor_N);
        if (shard_count > 1 && selected.size() < split_depth)
            required = global_cap ? 2 * limit : floor_N;
        for (int a : selected) {
            int sum = x + a;
            if ((cap >= 2 && sum > 2 * last) || sum >= next_excess) break;
            if ((global_cap || sum >= start) && reps[sum] + 2 > cap) {
                next_excess = sum;
                break;
            }
        }
        if (!allowed || next_excess <= required) continue;
        for (int a : selected) reps[x + a] += 2;
        ++reps[2*x];
        int next_gap = std::min(gap, next_excess);
        while (next_gap <= limit && next_gap < next_excess && reps[next_gap] > 0)
            ++next_gap;
        if (next_gap > x || x < start) {
            selected.push_back(x);
            visit(x, next_gap, next_excess);
            selected.pop_back();
        }
        --reps[2*x];
        for (int a : selected) reps[x + a] -= 2;
        if (stopped || reached) return;
    }
}

int main(int argc, char** argv) {
    if (argc != 6 && argc != 7 && argc != 9) {
        std::cerr << "usage: search cap limit seconds global|local n0 [reverse | shards shard floor_N]\n";
        return 2;
    }
    cap = std::atoi(argv[1]); limit = std::atoi(argv[2]);
    std::string mode = argv[4];
    if (mode != "global" && mode != "local") return 2;
    global_cap = mode == "global";
    reverse_order = argc == 7 && std::string(argv[6]) == "reverse";
    if (argc == 7 && !reverse_order) return 2;
    if (argc == 9) {
        shard_count = std::atoi(argv[6]);
        shard = std::atoi(argv[7]);
        floor_N = std::atoi(argv[8]);
        if (shard_count < 1 || shard < 0 || shard >= shard_count) return 2;
    }
    start = std::atoi(argv[5]);
    if (cap < 1 || limit < 0 || start < 0 || start > limit) return 2;
    int seconds = std::atoi(argv[3]);
    if (seconds < 1) return 2;
    auto begin = Clock::now();
    deadline = begin + std::chrono::seconds(seconds);
    reps.resize(2*limit+3);
    levels.resize(limit+2);
    visit(-1, start, 2*limit+1);
    std::cout << "{\"k\":" << cap << ",\"limit\":" << limit << ",\"n0\":" << start
              << ",\"mode\":\"" << argv[4] << "\",\"status\":\""
              << (reached ? "witness" : stopped ? "timeout" : "exhausted")
              << "\",\"nodes\":" << nodes << ",\"seconds\":"
              << std::chrono::duration<double>(Clock::now()-begin).count()
              << ",\"best_N\":" << best << ",\"max_degree\":" << max_degree
              << ",\"max_cardinality\":" << max_cardinality
              << ",\"shard_count\":" << shard_count << ",\"shard\":" << shard
              << ",\"floor_N\":" << floor_N << ",\"reverse\":" << (reverse_order ? "true" : "false")
              << ",\"levels\":[";
    for (size_t i=0; i<levels.size() && i<=static_cast<size_t>(best+2); ++i)
        std::cout << (i ? "," : "") << levels[i];
    std::cout << "],\"sets\":[";
    for (size_t i=0; i<witnesses.size(); ++i) {
        std::cout << (i ? ",[" : "[");
        for (size_t j=0; j<witnesses[i].size(); ++j)
            std::cout << (j ? "," : "") << witnesses[i][j];
        std::cout << ']';
    }
    std::cout << "]}\n";
}

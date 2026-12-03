// Independent bitset enumerator for k=6 or k=7.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using Clock = std::chrono::steady_clock;
using Word = uint64_t;
constexpr int capacity = 700;
int limit = 400, floor_N = -1;
constexpr size_t split_depth = 8;
constexpr int words = (2*capacity+64)/64;

struct Sums {
    std::array<Word, words> one{}, two{}, three{};
};
std::array<Word, words> members{}, diagonal{};
std::array<Word, capacity+2> levels{};
std::vector<int> selected;
std::vector<std::vector<int>> witnesses;
std::vector<std::vector<int>> longest;
Clock::time_point deadline;
Word nodes = 0, split_index = 0;
int shard_count = 1, shard = 0;
int best = -1, degree = -1;
size_t length = 0;
bool stopped = false, reached = false;

template <bool Even, bool Local>
void visit(const Sums& sums, int last, int gap, int excess) {
    if (selected.size() == split_depth && split_index++ % shard_count != shard) return;
    if (shard == 0 || selected.size() >= split_depth) {
        ++nodes;
        ++levels[selected.size()];
        degree = std::max(degree, last);
        if (selected.size() > length) {
            length = selected.size();
            longest.clear();
        }
        if (selected.size() == length) longest.push_back(selected);
        if (gap - 1 > best) {
            best = gap - 1;
            witnesses.clear();
        }
        if (gap - 1 == best) witnesses.push_back(selected);
    }
    if (gap > limit) { reached = true; return; }
    if ((nodes & 65535) == 0 && Clock::now() >= deadline) {
        stopped = true;
        return;
    }

    // A new off-diagonal pair contributes 2 to each position in x+A.
    // Here three off-diagonal pairs are forbidden for both caps, and two
    // with a diagonal are also forbidden when the cap is even.
    std::array<Word, words> blocked;
    for (int i = (last+1)/64; i <= 2*last/64; ++i)
        blocked[i] = sums.three[i] | (Even ? sums.two[i] & diagonal[i] : 0);
    for (int x = last+1; x <= gap; ++x) {
        const int first = x/64, finish = (x+last)/64, shift = x%64;
        std::array<Word, words> additions;
        Word carry = 0;
        int next_excess = excess;
        bool allowed = true;
        for (int i = first; i <= finish; ++i) {
            Word next = members[i-first];
            Word mask = (next << shift) | carry;
            additions[i] = mask;
            if (i <= 2*last/64) {
                Word hit = mask & blocked[i];
                if (hit) {
                    if constexpr (Local) {
                        next_excess = std::min(next_excess, 64*i + __builtin_ctzll(hit));
                        int required = selected.size() < split_depth ? floor_N : std::max(floor_N, best);
                        if (next_excess <= required) {
                            allowed = false;
                            break;
                        }
                    } else {
                        allowed = false;
                        break;
                    }
                }
            }
            carry = shift ? next >> (64-shift) : 0;
        }
        if (!allowed) continue;
        Sums child = sums;
        for (int i = first; i <= finish; ++i) {
            Word mask = additions[i];
            child.three[i] |= child.two[i] & mask;
            child.two[i] |= child.one[i] & mask;
            child.one[i] |= mask;
        }
        const Word member_bit = Word(1) << shift;
        const Word diagonal_bit = Word(1) << ((2*x)%64);
        diagonal[2*x/64] |= diagonal_bit;
        members[first] |= member_bit;
        selected.push_back(x);
        int word = gap/64;
        Word missing = ~(child.one[word] | diagonal[word]) & (~Word(0) << (gap%64));
        while (!missing) {
            ++word;
            missing = ~(child.one[word] | diagonal[word]);
        }
        const int next_gap = std::min({limit+1, next_excess, 64*word + __builtin_ctzll(missing)});
        if (next_gap > x) visit<Even, Local>(child, x, next_gap, next_excess);
        selected.pop_back();
        members[first] ^= member_bit;
        diagonal[2*x/64] ^= diagonal_bit;
        if (stopped || reached) return;
    }
}

void print_sets(const std::vector<std::vector<int>>& sets) {
    std::cout << '[';
    for (size_t i = 0; i < sets.size(); ++i) {
        if (i) std::cout << ',';
        std::cout << '[';
        for (size_t j = 0; j < sets[i].size(); ++j)
            std::cout << (j ? "," : "") << sets[i][j];
        std::cout << ']';
    }
    std::cout << ']';
}

int main(int argc, char** argv) {
    if (argc != 3 && argc != 5 && argc != 7) return 2;
    if (argc >= 5) {
        shard_count = std::atoi(argv[3]);
        shard = std::atoi(argv[4]);
        if (shard_count < 1 || shard < 0 || shard >= shard_count) return 2;
    }
    if (argc == 7) {
        floor_N = std::atoi(argv[5]);
        limit = std::atoi(argv[6]);
        if (floor_N < 0 || limit <= floor_N || limit > capacity) return 2;
    }
    int k = std::atoi(argv[1]), seconds = std::atoi(argv[2]);
    if ((k != 6 && k != 7) || seconds < 1) return 2;
    if (floor_N < 0 && k == 7) limit = 657;
    auto begin = Clock::now();
    deadline = begin + std::chrono::seconds(seconds);
    // Only 0 can begin a basis covering 0 through limit.
    members[0] = diagonal[0] = 1;
    selected.push_back(0);
    if (shard == 0) levels[0] = nodes = 1;
    if (floor_N >= 0) {
        if (k == 6) visit<true, true>(Sums{}, 0, 1, 2*limit+1);
        else visit<false, true>(Sums{}, 0, 1, 2*limit+1);
    } else {
        if (k == 6) visit<true, false>(Sums{}, 0, 1, 2*limit+1);
        else visit<false, false>(Sums{}, 0, 1, 2*limit+1);
    }
    std::cout << "{\"k\":" << k << ",\"mode\":\"" << (floor_N >= 0 ? "local" : "global")
              << "\",\"floor_N\":" << floor_N << ",\"n0\":0,\"limit\":" << limit
              << ",\"shard_count\":" << shard_count << ",\"shard\":" << shard
              << ",\"status\":\"" << (reached ? "witness" : stopped ? "timeout" : "exhausted")
              << "\",\"nodes\":" << nodes << ",\"seconds\":"
              << std::chrono::duration<double>(Clock::now()-begin).count()
              << ",\"best_N\":" << best << ",\"max_degree\":" << degree
              << ",\"max_cardinality\":" << length << ",\"levels\":[";
    for (size_t i = 0; i <= length; ++i) std::cout << (i ? "," : "") << levels[i];
    std::cout << "],\"sets\":";
    print_sets(witnesses);
    std::cout << ",\"longest_sets\":";
    print_sets(longest);
    std::cout << "}\n";
}

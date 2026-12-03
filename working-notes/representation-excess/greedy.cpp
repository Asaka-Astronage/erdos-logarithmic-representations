#include <algorithm>
#include <array>
#include <cstdint>
#include <cmath>
#include <tuple>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>

enum class Rule { OriginalOverlap, OriginalPeak, Overlap, Peak, Window, Mix, Soft, Roll, Cap, CapAll, Reserve };

Rule parse_rule(const std::string& name) {
    if (name == "original_overlap") return Rule::OriginalOverlap;
    if (name == "original_peak") return Rule::OriginalPeak;
    if (name == "overlap") return Rule::Overlap;
    if (name == "peak") return Rule::Peak;
    if (name == "window") return Rule::Window;
    if (name == "mix") return Rule::Mix;
    if (name == "cap_all") return Rule::CapAll;
    if (name == "reserve") return Rule::Reserve;
    if (name == "cap") return Rule::Cap;
    if (name == "soft") return Rule::Soft;
    if (name == "roll") return Rule::Roll;
    throw std::invalid_argument("unknown rule");
}

// Record the first gap and the element chosen. An independent Python replay
// computes all statistics from these witnesses, without using the scores.
int main(int argc, char** argv) {
    if (argc != 8) {
        std::cerr << "greedy RULE N SEED SAMPLE WINDOW_DIVISOR WEIGHT OUTPUT\n";
        return 1;
    }
    Rule rule = parse_rule(argv[1]);
    const int limit = std::stoi(argv[2]);
    std::mt19937 rng(std::stoul(argv[3]));
    const int sample = std::stoi(argv[4]), divisor = std::stoi(argv[5]), weight = std::stoi(argv[6]);
    std::ofstream witness(argv[7]);
    if (!witness || limit < 1 || divisor <= 0 || sample < 0) return 2;
    std::vector<int> items{0}, partners;
    std::vector<int> r(2*limit+1,0);
    std::vector<unsigned char> present(limit+1,0);
    present[0] = 1;
    r[0] = 1;
    witness << "gap\telement\n0\t0\n";
    const bool include_half = rule == Rule::CapAll || rule == Rule::Reserve;
    const bool capped = rule == Rule::Cap || include_half;
    const bool random_ties = include_half && std::stoul(argv[3])!=0;
    const bool original = rule == Rule::OriginalOverlap || rule == Rule::OriginalPeak;
    const bool peak_first = rule == Rule::Peak || rule == Rule::OriginalPeak;
    const bool forward = rule == Rule::Window || rule == Rule::Mix || rule == Rule::Roll;
    std::vector<double> penalties(1,1.0);

    for (int n = 1; n <= limit; ++n) {
        if (r[n] != 0) continue;
        partners = items;
        if (sample > 0 && int(partners.size()) > sample) {
            std::shuffle(partners.begin(), partners.end(), rng);
            partners.resize(sample);
        }
        if (include_half && n%2==0) partners.push_back(n/2);
        if (random_ties) std::shuffle(partners.begin(),partners.end(),rng);
        const int cap = weight>0 ? weight : std::max(2,int(std::floor(std::log2(n+1.)/2))-weight);
        const int horizon = n + std::max(64,n/divisor);
        // "mix" sometimes enforces the smallest peak as its leading criterion.
        const bool protect_peak = rule == Rule::Mix && rng()%4 != 0;
        std::array<int,3> best{INT32_MAX,INT32_MAX,INT32_MAX};
        int chosen = -1;
        std::vector<std::tuple<int,int,int>> shortlist;
        double best_soft = HUGE_VAL;
        for (int b : partners) {
            int a = n-b, previously_seen = 0, max_old = 0, near_new = 0;
            int near_cap = 0;
            if (rule == Rule::Soft) {
                double cost = penalties[r[2*a]];
                for (int c : items) cost += penalties[r[a+c]];
                if (cost < best_soft) { best_soft = cost; chosen = a; }
                continue;
            }
            if (forward) {
                for (int c : items) {
                    const int s = a+c, h = r[s];
                    previously_seen += h != 0;
                    max_old = std::max(max_old,h);
                    near_new += h == 0 && s >= n && s <= horizon;
                }
            } else if (rule == Rule::Reserve) {
                for (int c : items) {
                    int h = r[a+c];
                    previously_seen += h != 0;
                    max_old = std::max(max_old,h);
                    near_cap += 4*(h>=cap-2)+12*(h>=cap-1);
                }
                int h=r[2*a];
                near_cap += 4*(h>=cap-2)+12*(h>=cap-1);
            } else if (peak_first || capped) {
                for (int c : items) {
                    int h = r[a+c];
                    previously_seen += h != 0;
                    max_old = std::max(max_old,h);
                }
            } else {
                for (int c : items) previously_seen += r[a+c] != 0;
            }
            if (!original) {
                int h = r[2*a];
                previously_seen += h != 0;
                max_old = std::max(max_old,h);
                near_new += h == 0 && 2*a >= n && 2*a <= horizon;
            }
            const std::array<int,3> score{
                capped ? std::max(0,max_old+1-cap) : (peak_first || protect_peak ? max_old : 0),
                previously_seen + near_cap - (forward ? weight*near_new : 0),
                forward ? max_old : 0};
            if (rule == Rule::Roll) shortlist.emplace_back(score[1],max_old,a);
            if (score < best) { best = score; chosen = a; }
        }
        if (rule == Rule::Roll) {
            // Test the next repair on a scratch description of the first 48 gaps.
            const auto keep = std::min<std::size_t>(8,shortlist.size());
            std::partial_sort(shortlist.begin(),shortlist.begin()+keep,shortlist.end());
            std::vector<int> gaps;
            for (int g=n+1; g<=std::min(limit,horizon) && gaps.size()<48; ++g)
                if (r[g]==0) gaps.push_back(g);
            std::array<int,3> best_trial{INT32_MAX,INT32_MAX,INT32_MAX};
            for (std::size_t i=0; i<keep; ++i) {
                auto [first_cost,peak,a] = shortlist[i];
                std::vector<int> left;
                for (int g : gaps)
                    if (g!=2*a && !(g>=a && present[g-a])) left.push_back(g);
                int after_two = int(left.size());
                if (!left.empty()) {
                    int k=std::min(24,int(partners.size()));
                    for (int j=0; j<=k; ++j) {
                        int b = left.front() - (j==k ? a : partners[j]);
                        if (b<=0) continue;
                        int remaining=0;
                        for (int g : left)
                            remaining += g!=2*b && g!=a+b && !(g>=b && present[g-b]);
                        after_two = std::min(after_two,remaining);
                    }
                }
                std::array<int,3> trial{first_cost+64*after_two,peak,a};
                if (trial<best_trial) {best_trial=trial; chosen=a;}
            }
        }
        if (chosen <= 0) throw std::logic_error("no candidate");
        int highest = ++r[2*chosen];
        for (int c : items) highest = std::max(highest,++r[chosen+c]);
        if (rule == Rule::Soft) {
            while (int(penalties.size()) <= highest)
                penalties.push_back(std::ldexp(1.,weight*int(penalties.size())));
        }
        present[chosen]=1;
        items.push_back(chosen);
        witness << n << '\t' << chosen << '\n';
    }
    if (!witness) throw std::runtime_error("could not write witness");
}

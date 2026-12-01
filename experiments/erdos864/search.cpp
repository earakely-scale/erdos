#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <string>
#include <utility>
#include <vector>

using SmallMask = __uint128_t;
using LargeMask = std::bitset<192>;

template <typename Mask>
struct Bits;

template <>
struct Bits<SmallMask> {
    static SmallMask bit(int i) { return SmallMask{1} << i; }
    static SmallMask positive_below(int i) { return bit(i) - 2; }

    static int count(SmallMask mask) {
        return __builtin_popcountll(static_cast<uint64_t>(mask))
            + __builtin_popcountll(static_cast<uint64_t>(mask >> 64));
    }

    static int first(SmallMask mask) {
        const auto low = static_cast<uint64_t>(mask);
        return low ? __builtin_ctzll(low) : 64 + __builtin_ctzll(static_cast<uint64_t>(mask >> 64));
    }

    static int last(SmallMask mask) {
        const auto high = static_cast<uint64_t>(mask >> 64);
        return high ? 127 - __builtin_clzll(high) : 63 - __builtin_clzll(static_cast<uint64_t>(mask));
    }

    static bool any(SmallMask mask) { return mask != 0; }
};

template <>
struct Bits<LargeMask> {
    static LargeMask bit(int i) { return LargeMask{}.set(i); }

    static LargeMask positive_below(int i) {
        return (LargeMask{}.set() >> (192 - i)).reset(0);
    }

    static int count(const LargeMask& mask) { return static_cast<int>(mask.count()); }
    static int first(const LargeMask& mask) { return static_cast<int>(mask._Find_first()); }
    static int last(LargeMask mask) {
        for (int offset = 128; offset >= 0; offset -= 64) {
            const auto word = (mask >> offset).to_ullong();
            if (word) return offset + 63 - __builtin_clzll(word);
        }
        return -1;
    }

    static bool any(const LargeMask& mask) { return mask.any(); }
};

template <typename Mask>
class Interval {
    using B = Bits<Mask>;
    int limit;
    bool three_sum;
    Mask domain;
    const std::vector<std::vector<int>>& ordinary;
    int target;
    int nearby_count;
    bool use_nearby_bound;
    std::vector<int> path;
    std::vector<int> best;

    int nearby_sum_bound(int leftmost, int rightmost) const {
        const int depth = static_cast<int>(path.size());
        int bound = 0;
        for (int i = 0; i < 3; ++i) {
            const int small = i < depth ? path[i] : leftmost + i - depth;
            bound += (3 - i) * (rightmost - i - small);
        }
        return bound;
    }

    void visit(Mask candidates, Mask differences, Mask sums, Mask triples, int nearby_excess) {
        if (!B::any(candidates)) return;
        const int rightmost = B::last(candidates);
        while (B::any(candidates) && static_cast<int>(best.size()) < target &&
               static_cast<int>(path.size()) + B::count(candidates) >= target) {
            const int x = B::first(candidates);
            const int depth = static_cast<int>(path.size());
            const int need = target - depth;
            if (use_nearby_bound &&
                nearby_sum_bound(x, rightmost) < nearby_count * (nearby_count + 1) / 2 + nearby_excess) {
                return;
            }
            const int span = rightmost - x + 1;
            if (span < static_cast<int>(ordinary.size()) &&
                static_cast<int>(ordinary[span].size()) < need) return;
            const Mask short_differences = B::positive_below(span);
            if (need * (need - 1) / 2 > B::count(short_differences & ~differences)) return;

            candidates ^= B::bit(x);
            Mask next_diff = differences;
            Mask next_sums = sums;
            Mask remaining = candidates;
            for (const int a : path) {
                next_diff |= B::bit(x - a);
                if (three_sum && x + a <= limit) next_sums |= B::bit(x + a);
            }
            if (three_sum && 2 * x <= limit) next_sums |= B::bit(2 * x);

            Mask next_triples = triples;
            if (three_sum) {
                next_triples |= (next_sums << x) & domain;
                remaining &= ~next_triples;
            }

            // Old candidates were already compatible with the old prefix.
            // A new difference y-a must avoid old and newly inserted differences.
            // Equality of two differences with upper endpoint y is impossible.
            for (const int a : path) remaining &= ~(next_diff << a);
            remaining &= ~(next_diff << x);

            int next_excess = nearby_excess;
            if (use_nearby_bound) {
                for (int offset = 1; offset <= std::min(3, depth); ++offset) {
                    next_excess += std::max(0, x - path[depth - offset] - nearby_count);
                }
            }
            path.push_back(x);
            if (path.size() > best.size()) best = path;
            visit(remaining, next_diff, next_sums, next_triples, next_excess);
            path.pop_back();
        }
    }

public:
    Interval(int n, bool forbid_three_sum, const std::vector<std::vector<int>>& ordinary_witnesses,
             int goal)
        : limit(n), three_sum(forbid_three_sum), domain(B::positive_below(n + 1)),
          ordinary(ordinary_witnesses), target(goal), nearby_count(3 * goal - 6),
          // The bound is cheapest to use when the unrestricted span is close to it.
          use_nearby_bound(goal >= 6 &&
                           6 * (n - 1) - 8 <= nearby_count * (nearby_count + 1) / 2 + 120) {}

    std::vector<int> solve(std::vector<int> seed = {}) {
        best = std::move(seed);
        if (three_sum) {
            visit(domain, 0, 0, 0, 0);
        } else {
            // Translation preserves the Sidon condition and lets us fix the minimum.
            if (best.empty()) best = {1};
            path.push_back(1);
            visit(domain ^ B::bit(1), 0, 0, 0, 0);
            path.pop_back();
        }
        return best;
    }
};

using Residues = std::array<uint64_t, 3>;

static bool add_residue(Residues& mask, int s) {
    const uint64_t flag = uint64_t{1} << (s % 64);
    auto& word = mask[s / 64];
    if (word & flag) return false;
    word |= flag;
    return true;
}

class Cyclic {
    int modulus;
    std::vector<std::vector<int>> orbits;
    std::vector<std::vector<int>> best;
    std::vector<int> path;
    int best_size = 0;

    bool extend(Residues& used, int orbit) const {
        const auto& incoming = orbits[orbit];
        for (size_t i = 0; i < incoming.size(); ++i) {
            for (size_t j = i; j < incoming.size(); ++j) {
                const int s = (incoming[i] + incoming[j]) % modulus;
                if (s && !add_residue(used, s)) return false;
            }
            for (const int index : path) {
                for (const int a : orbits[index]) {
                    const int s = (incoming[i] + a) % modulus;
                    if (s && !add_residue(used, s)) return false;
                }
            }
        }
        return true;
    }

    int upper_bound(int size, int available) const {
        int upper = size + available;
        // Each element has exactly one opposite. At most two are self-inverse.
        while (upper * (upper + 1) / 2 - (upper + 2) / 2 > modulus - 1) --upper;
        return upper;
    }

    void visit(const std::vector<int>& candidates, Residues used, int size) {
        int available = 0;
        for (const int idx : candidates) available += static_cast<int>(orbits[idx].size());
        for (size_t pos = 0; pos < candidates.size(); ++pos) {
            if (upper_bound(size, available) <= best_size) return;
            const int idx = candidates[pos];
            const int weight = static_cast<int>(orbits[idx].size());
            available -= weight;
            Residues next_used = used;
            if (!extend(next_used, idx)) continue;
            path.push_back(idx);
            if (size + weight > best_size) {
                best_size = size + weight;
                best.clear();
                for (const int chosen : path) best.push_back(orbits[chosen]);
            }
            std::vector<int> remaining;
            for (size_t j = pos + 1; j < candidates.size(); ++j) {
                Residues probe = next_used;
                if (extend(probe, candidates[j])) remaining.push_back(candidates[j]);
            }
            visit(remaining, next_used, size + weight);
            path.pop_back();
        }
    }

public:
    explicit Cyclic(int n) : modulus(n) {
        orbits.push_back({0});
        if (n % 2 == 0) orbits.push_back({n / 2});
        for (int a = 1; a * 2 < n; ++a) orbits.push_back({a, n - a});
    }

    std::vector<int> solve() {
        std::vector<int> candidates;
        for (size_t i = 0; i < orbits.size(); ++i) candidates.push_back(static_cast<int>(i));
        visit(candidates, {}, 0);
        std::vector<int> witness;
        for (const auto& orbit : best) witness.insert(witness.end(), orbit.begin(), orbit.end());
        std::sort(witness.begin(), witness.end());
        return witness;
    }
};

static void print_witness(const std::vector<int>& witness) {
    for (const int x : witness) std::cout << ' ' << x;
    std::cout << '\n';
}

// Feasibility for a fixed size is monotone in the interval width.
template <typename Mask>
static void extend_table(int end, bool three_sum, std::vector<std::vector<int>>& table,
                         const std::vector<std::vector<int>>& ordinary) {
    while (static_cast<int>(table.size()) <= end) {
        const auto incumbent = table.back();
        const int target = static_cast<int>(incumbent.size()) + 1;
        const auto attempt = [&](int n) {
            if (three_sum) {
                const int cutoff = n / 3;
                const auto& translated = ordinary[n - cutoff];
                if (static_cast<int>(translated.size()) >= target) {
                    auto witness = translated;
                    for (int& a : witness) a += cutoff;
                    return witness;
                }
            }
            return Interval<Mask>(n, three_sum, ordinary, target).solve(incumbent);
        };

        auto witness = attempt(end);
        if (static_cast<int>(witness.size()) < target) {
            table.resize(end + 1, incumbent);
            return;
        }
        int no = static_cast<int>(table.size()) - 1;
        int yes = end;
        while (no + 1 < yes) {
            const int middle = (no + yes) / 2;
            auto probe = attempt(middle);
            if (static_cast<int>(probe.size()) >= target) {
                yes = middle;
                witness = std::move(probe);
            } else {
                no = middle;
            }
        }
        table.resize(yes, incumbent);
        table.push_back(std::move(witness));
    }
}

template <typename Mask>
static void interval_table(int limit, std::vector<std::vector<int>>& ordinary,
                           std::vector<std::vector<int>>& three_sum_free) {
    constexpr int block_size = 8;
    while (static_cast<int>(ordinary.size()) <= limit) {
        const int first = static_cast<int>(ordinary.size());
        const int end = std::min(first + block_size - 1, limit);
        extend_table<Mask>(end, false, ordinary, ordinary);
        extend_table<Mask>(end, true, three_sum_free, ordinary);
        for (int n = first; n <= end; ++n) {
            std::cout << n << ' ' << three_sum_free[n].size() << ' ' << ordinary[n].size()
                      << ' ' << ordinary[n - n / 3].size();
            print_witness(three_sum_free[n]);
        }
        std::cout << std::flush;
    }
}

int main(int argc, char** argv) {
    if (argc != 3) {
        std::cerr << "usage: search interval|cyclic LIMIT\n";
        return 2;
    }
    const std::string mode = argv[1];
    const int limit = std::stoi(argv[2]);
    if (limit < 1 || (mode == "interval" && limit > 191) ||
        (mode == "cyclic" && limit > 150) || (mode != "interval" && mode != "cyclic")) {
        std::cerr << "interval limit: 1..191; cyclic limit: 1..150\n";
        return 2;
    }
    if (mode == "cyclic") {
        for (int n = 1; n <= limit; ++n) {
            const auto witness = Cyclic(n).solve();
            std::cout << n << ' ' << witness.size();
            print_witness(witness);
        }
    } else {
        std::vector<std::vector<int>> ordinary(1);
        std::vector<std::vector<int>> three_sum_free(1);
        interval_table<SmallMask>(std::min(limit, 126), ordinary, three_sum_free);
        interval_table<LargeMask>(limit, ordinary, three_sum_free);
    }
}

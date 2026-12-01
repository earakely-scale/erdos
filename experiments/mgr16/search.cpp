// Search subsets of cut and stretched Golomb rulers.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string_view>
#include <vector>

namespace {
constexpr int order = 16;
constexpr int maximum_modulus = 354;
using Mask = uint32_t;

struct Seed {
    int period;
    std::vector<int> marks;
};

class Search {
public:
    Search(int modulus, int min_retained) : modulus(modulus), min_retained(min_retained) {
        for (int i = 0; i < modulus; ++i) {
            for (int j = 0; j < modulus; ++j) {
                int d = std::abs(i - j);
                distances[i][j] = std::min(d, modulus - d);
            }
        }
    }

    bool try_marks(const std::vector<int>& marks) {
        // The masks index the normalized, sorted, distinct residues.
        residues.clear();
        for (int mark : marks) residues.push_back(mark % modulus);
        std::sort(residues.begin(), residues.end());
        residues.erase(std::unique(residues.begin(), residues.end()), residues.end());
        return try_residues();
    }

    bool try_sorted(const std::vector<int>& marks) {
        if (marks.back() >= modulus) return try_marks(marks);
        residues = marks;
        return try_residues();
    }

    void print() const {
        std::cout << modulus;
        for (int mark : witness) std::cout << ' ' << mark;
        std::cout << std::endl;
    }

private:
    int modulus;
    int min_retained;
    std::vector<int> residues;
    std::vector<int> witness;
    std::array<std::array<int, maximum_modulus>, maximum_modulus> distances;

    bool try_residues() {
        if (residues.size() < static_cast<size_t>(min_retained)) return false;
        return select((Mask{1} << residues.size()) - 1);
    }

    size_t add_distances(std::array<Mask, maximum_modulus / 2 + 1>& used,
                         int mark, int (&added)[order]) const {
        size_t count = 0;
        for (int other : witness) {
            int distance = distances[mark][other];
            if (!distance || 2 * distance == modulus || used[distance]) break;
            added[count++] = distance;
            used[distance] = 1;
        }
        return count;
    }

    bool extend(std::array<Mask, maximum_modulus / 2 + 1>& used, int first) {
        if (witness.size() == order) return true;
        for (int mark = first; mark < modulus; ++mark) {
            int added[order];
            const size_t count = add_distances(used, mark, added);
            if (count == witness.size()) {
                witness.push_back(mark);
                if (extend(used, mark + 1)) return true;
                witness.pop_back();
            }
            for (size_t i = 0; i < count; ++i) used[added[i]] = 0;
        }
        return false;
    }

    bool select(Mask active) {
        std::array<Mask, maximum_modulus / 2 + 1> used;
        std::fill_n(used.begin(), modulus / 2 + 1, Mask{0});
        for (Mask high = active; high; high &= high - 1) {
            int i = std::countr_zero(high);
            for (Mask low = high & (high - 1); low; low &= low - 1) {
                int j = std::countr_zero(low);
                int distance = distances[residues[i]][residues[j]];
                Mask endpoints = (Mask{1} << i) | (Mask{1} << j);
                if (2 * distance == modulus || used[distance]) {
                    if (std::popcount(active) == min_retained) return false;
                    Mask conflict = endpoints | used[distance];
                    for (; conflict; conflict &= conflict - 1) {
                        Mask remove = conflict & (Mask{0} - conflict);
                        if (select(active ^ remove)) return true;
                    }
                    return false;
                }
                used[distance] = endpoints;
            }
        }
        while (std::popcount(active) > order) active &= active - 1;
        witness.clear();
        for (; active; active &= active - 1) {
            witness.push_back(residues[std::countr_zero(active)]);
        }
        if (!extend(used, 0)) return false;
        std::sort(witness.begin(), witness.end());
        return true;
    }
};

std::vector<std::vector<int>> cuts(const Seed& seed) {
    if (seed.period == 0) return {seed.marks};
    std::vector<std::vector<int>> result;
    for (int multiplier = 1; multiplier < seed.period; ++multiplier) {
        if (std::gcd(multiplier, seed.period) != 1) continue;
        std::vector<int> orbit;
        for (int mark : seed.marks) orbit.push_back(multiplier * mark % seed.period);
        for (int first : orbit) {
            std::vector<int> cut;
            for (int mark : orbit) cut.push_back((mark - first + seed.period) % seed.period);
            std::sort(cut.begin(), cut.end());
            result.push_back(std::move(cut));
        }
    }
    std::sort(result.begin(), result.end());
    result.erase(std::unique(result.begin(), result.end()), result.end());
    return result;
}

// Change a second gap by shift, leaving the rest of the total change in the cut gap.
bool try_two_gaps(Search& search, const std::vector<int>& cut, int delta) {
    std::vector<int> marks = cut;
    const int sign = delta < 0 ? -1 : 1;
    for (size_t split = 1; split < cut.size(); ++split) {
        for (int shift = sign; shift != delta; shift += sign) {
            if (cut[split] - cut[split - 1] + shift < 1) break;
            for (size_t i = split; i < cut.size(); ++i) marks[i] = cut[i] + shift;
            if (search.try_sorted(marks)) return true;
        }
        marks = cut;
    }
    return false;
}
}  // namespace

int main(int argc, char** argv) {
    if (argc != 2 && argc != 3) {
        throw std::runtime_error("usage: search modulus [two-gaps|repair]");
    }
    const std::string_view mode = argc == 3 ? argv[2] : "";
    if (mode != "" && mode != "two-gaps" && mode != "repair") {
        throw std::runtime_error("unknown search mode");
    }
    int modulus = std::stoi(argv[1]);
    if (modulus < 241 || modulus > maximum_modulus) {
        throw std::runtime_error("modulus must be in 241..354");
    }
    Search search(modulus, mode == "repair" ? 14 : order);
    int period, size;
    while (std::cin >> period) {
        if (!(std::cin >> size) || size < order || size > 24 || period < 0 || period > 10000) {
            throw std::runtime_error("invalid seed header");
        }
        Seed seed{period, std::vector<int>(size)};
        for (int& mark : seed.marks) {
            if (!(std::cin >> mark) || mark < 0 || mark >= (period ? period : 10000)) {
                throw std::runtime_error("invalid seed mark");
            }
        }
        const int delta = modulus - period;
        if (mode == "two-gaps" && (period == 0 || std::abs(delta) < 2
                                    || std::abs(delta) > 35 || size > 19)) continue;
        if (mode == "repair" && size > 19) continue;
        for (const auto& cut : cuts(seed)) {
            const bool found = mode == "two-gaps" ? try_two_gaps(search, cut, delta)
                                                   : search.try_marks(cut);
            if (found) {
                search.print();
                return 0;
            }
        }
    }
    return 1;
}

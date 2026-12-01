#include <algorithm>
#include <bitset>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

constexpr int max_modulus = 512;
using Mask = std::bitset<max_modulus / 2 + 1>;

struct Contribution {
    Mask sums;
    bool valid = true;
};

struct Candidate {
    int orbit;
    Mask sums;
};

class Search {
    int modulus;
    int half;
    std::vector<int> gcds;
    std::vector<Contribution> internal;
    std::vector<std::vector<Contribution>> cross;
    std::vector<std::vector<int>> pair_score;
    std::vector<int> path;
    std::vector<int> best;
    int best_size = 0;
    int bound = 0;

    int fold(int x) const {
        x %= modulus;
        return std::min(x, modulus - x);
    }

    bool singleton(int orbit) const {
        return orbit == 0 || 2 * orbit == modulus;
    }

    std::vector<int> residues(int orbit) const {
        if (singleton(orbit)) return {orbit};
        return {orbit, modulus - orbit};
    }

    Contribution contribution(int a, int b) const {
        Contribution result;
        std::vector<int> seen;
        for (int x : residues(a)) {
            for (int y : residues(b)) {
                if (a == b && x > y) continue;
                const int sum = (x + y) % modulus;
                if (!sum) continue;
                if (std::find(seen.begin(), seen.end(), sum) != seen.end()) {
                    result.valid = false;
                    return result;
                }
                seen.push_back(sum);
                result.sums.set(fold(sum));
            }
        }
        return result;
    }

    void record(int size) {
        if (size <= best_size) return;
        best_size = size;
        best = path;
    }

    void prepare_scores(int anchor, const std::vector<int>& eligible,
                        const std::vector<int>& units) {
        const int unavailable = half + 1;
        for (int x : eligible) {
            for (int y : eligible) pair_score[x][y] = unavailable;
        }
        for (int x : eligible) {
            if (gcds[x] != anchor) continue;
            for (int u : units) {
                if (fold(u * x) != anchor) continue;
                for (int y : eligible) {
                    const int score = std::min(pair_score[x][y], fold(u * y));
                    pair_score[x][y] = pair_score[y][x] = score;
                }
            }
        }
    }

    std::vector<Candidate> after(const std::vector<Candidate>& candidates, size_t pos,
                                 const Mask& next_used, int min_score) const {
        const Candidate& chosen = candidates[pos];
        std::vector<Candidate> remaining;
        remaining.reserve(candidates.size() - pos - 1);
        for (size_t i = pos + 1; i < candidates.size(); ++i) {
            const Candidate& other = candidates[i];
            const Contribution& joined = cross[chosen.orbit][other.orbit];
            if (pair_score[chosen.orbit][other.orbit] < min_score || !joined.valid ||
                (chosen.sums & other.sums).any() ||
                (joined.sums & (next_used | other.sums)).any()) continue;
            remaining.push_back({other.orbit, other.sums | joined.sums});
        }
        return remaining;
    }

    void visit(const std::vector<Candidate>& candidates, const Mask& used,
               int size, int min_score) {
        for (size_t pos = 0; pos < candidates.size(); ++pos) {
            if (best_size == bound ||
                size + 2 * static_cast<int>(candidates.size() - pos) <= best_size) return;
            const Candidate& chosen = candidates[pos];
            path.push_back(chosen.orbit);
            record(size + 2);
            if (best_size < bound) {
                const Mask next_used = used | chosen.sums;
                visit(after(candidates, pos, next_used, min_score), next_used, size + 2, min_score);
            }
            path.pop_back();
        }
    }

    void search_anchor(const std::vector<int>& singletons, const std::vector<int>& eligible,
                       int anchor) {
        Mask used;
        for (int x : singletons) used |= internal[x].sums;
        if (singletons.size() == 2) used |= cross[0][half].sums;
        path = singletons;
        const int size = static_cast<int>(path.size());
        record(size);

        bound = size;
        // With s singleton orbits and k total terms, the k(k+1)/2
        // unordered pairs include (k+s)/2 pairs summing to zero.
        while ((bound + 2) * (bound + 2) - size <= 2 * (modulus - 1)) bound += 2;
        if (best_size >= bound) return;

        Mask anchor_sums = internal[anchor].sums;
        for (int x : singletons) {
            const Contribution& joined = cross[x][anchor];
            if (!joined.valid || (anchor_sums & joined.sums).any()) return;
            anchor_sums |= joined.sums;
        }
        if ((anchor_sums & used).any()) return;
        used |= anchor_sums;
        path.push_back(anchor);
        record(size + 2);
        if (best_size >= bound) return;

        std::vector<Candidate> candidates;
        for (int y : eligible) {
            if (y == anchor || !internal[y].valid) continue;
            Mask sums = internal[y].sums;
            bool valid = true;
            for (int x : path) {
                const Contribution& joined = cross[x][y];
                if (!joined.valid || (sums & joined.sums).any()) {
                    valid = false;
                    break;
                }
                sums |= joined.sums;
            }
            if (valid && (sums & used).none()) candidates.push_back({y, sums});
        }

        for (size_t pos = 0; pos < candidates.size(); ++pos) {
            if (best_size >= bound ||
                size + 2 + 2 * static_cast<int>(candidates.size() - pos) <= best_size) break;
            const Candidate& second = candidates[pos];
            if (pair_score[anchor][second.orbit] != second.orbit) continue;
            path.push_back(second.orbit);
            record(size + 4);
            if (best_size < bound) {
                const Mask next_used = used | second.sums;
                auto remaining = after(candidates, pos, next_used, second.orbit);
                std::vector<Candidate> filtered;
                filtered.reserve(remaining.size());
                for (const Candidate& candidate : remaining) {
                    if (pair_score[anchor][candidate.orbit] >= second.orbit) {
                        filtered.push_back(candidate);
                    }
                }
                visit(filtered, next_used, size + 4, second.orbit);
            }
            path.pop_back();
        }
    }

public:
    explicit Search(int n)
        : modulus(n), half(n / 2), gcds(half + 1), internal(half + 1),
          cross(half + 1, std::vector<Contribution>(half + 1)),
          pair_score(half + 1, std::vector<int>(half + 1)) {
        for (int x = 0; x <= half; ++x) {
            gcds[x] = std::gcd(x, modulus);
            internal[x] = contribution(x, x);
            for (int y = 0; y < x; ++y) cross[x][y] = cross[y][x] = contribution(x, y);
        }
    }

    std::vector<int> solve() {
        std::vector<std::vector<int>> singleton_sets = {{0}, {}};
        if (modulus % 2 == 0) {
            singleton_sets.push_back({half});
            singleton_sets.insert(singleton_sets.begin(), {0, half});
        }
        for (const auto& singletons : singleton_sets) {
            path = singletons;
            record(static_cast<int>(path.size()));
        }

        std::vector<int> units;
        for (int u = 1; u <= half; ++u) {
            if (gcds[u] == 1) units.push_back(u);
        }
        for (int anchor = 1; anchor <= half; ++anchor) {
            if (singleton(anchor) || gcds[anchor] != anchor || !internal[anchor].valid) continue;
            std::vector<int> eligible;
            for (int x = anchor; x <= half; ++x) {
                if (!singleton(x) && gcds[x] >= anchor && internal[x].valid) eligible.push_back(x);
            }
            prepare_scores(anchor, eligible, units);
            for (const auto& singletons : singleton_sets) {
                search_anchor(singletons, eligible, anchor);
            }
        }

        std::vector<int> result;
        for (int orbit : best) {
            for (int value : residues(orbit)) result.push_back(value);
        }
        std::sort(result.begin(), result.end());
        return result;
    }
};

int main(int argc, char** argv) {
    try {
        if (argc != 3) throw std::invalid_argument("usage: search FIRST LAST");
        const int first = std::stoi(argv[1]);
        const int last = std::stoi(argv[2]);
        if (first < 1 || first > last || last > max_modulus) {
            throw std::invalid_argument("expected 1 <= FIRST <= LAST <= 512");
        }
        for (int n = first; n <= last; ++n) {
            const auto witness = Search(n).solve();
            std::cout << n << ' ' << witness.size();
            for (int value : witness) std::cout << ' ' << value;
            std::cout << std::endl;
        }
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 2;
    }
}

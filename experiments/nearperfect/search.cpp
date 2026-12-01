#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>

class Search {
public:
    Search(int modulus, int size, int missing)
        : modulus(modulus), size(size), missing(missing),
          distance_bits(modulus, std::vector<std::uint64_t>(modulus)) {
        for (int a = 0; a < modulus; ++a) {
            for (int b = a + 1; b < modulus; ++b) {
                const int gap = b - a;
                const int distance = std::min(gap, modulus - gap);
                const auto bit = std::uint64_t{1} << (distance - 1);
                distance_bits[a][b] = distance_bits[b][a] = bit;
            }
        }
    }

    void run() {
        // Every solution has an ordered pair of this difference.
        const int anchor = missing == 1 ? 2 : 1;
        marks = {0, anchor};
        const auto used = distance_bits[0][missing] | distance_bits[0][anchor];
        std::vector<int> candidates;
        for (int x = 1; x < modulus; ++x) {
            if (x != anchor && extend(x, used)) {
                candidates.push_back(x);
            }
        }
        visit(candidates, used);
    }

    void print() const {
        std::cout << "k=" << size << " n=" << modulus << " d=" << missing
                  << " nodes=" << nodes << " anchored_sets=" << solutions;
        if (!witness.empty()) {
            std::cout << " witness=";
            for (std::size_t i = 0; i < witness.size(); ++i) {
                if (i != 0) {
                    std::cout << ',';
                }
                std::cout << witness[i];
            }
        }
        std::cout << '\n';
    }

private:
    std::uint64_t extend(int x, std::uint64_t used) const {
        for (const int y : marks) {
            const auto bit = distance_bits[x][y];
            if (used & bit) {
                return 0;
            }
            used |= bit;
        }
        return used;
    }

    void visit(const std::vector<int>& candidates, std::uint64_t used) {
        ++nodes;
        if (static_cast<int>(marks.size()) == size) {
            ++solutions;
            if (witness.empty()) {
                witness = marks;
                std::sort(witness.begin(), witness.end());
            }
            return;
        }
        const auto needed = size - marks.size();
        for (std::size_t i = 0; i + needed <= candidates.size(); ++i) {
            const int x = candidates[i];
            const auto next_used = extend(x, used);
            marks.push_back(x);

            std::vector<int> next;
            next.reserve(candidates.size() - i - 1);
            for (std::size_t j = i + 1; j < candidates.size(); ++j) {
                if (extend(candidates[j], next_used)) {
                    next.push_back(candidates[j]);
                }
            }
            visit(next, next_used);
            marks.pop_back();
        }
    }

    int modulus;
    int size;
    int missing;
    std::vector<std::vector<std::uint64_t>> distance_bits;
    std::vector<int> marks;
    std::vector<int> witness;
    std::uint64_t nodes = 0;
    std::uint64_t solutions = 0;
};

int main() {
    std::cout << "k=1 n=3 d=1 anchored_sets=1 witness=0\n";
    // At k=11 the largest undirected distance is 56, within the mask.
    for (int k = 2; k <= 11; ++k) {
        const int n = k * (k - 1) + 3;
        for (int d = 1; d < n; ++d) {
            if (std::gcd(d, n) == d) {
                Search search(n, k, d);
                search.run();
                search.print();
            }
        }
    }
}

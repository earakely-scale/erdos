#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <optional>
#include <set>
#include <string>
#include <utility>
#include <vector>

using DistanceMask = unsigned __int128;
constexpr int max_modulus = 183;
constexpr int max_q = 13;

struct PointMask {
    std::array<std::uint64_t, 3> words{};

    void insert(int point) {
        words[point / 64] |= std::uint64_t{1} << (point % 64);
    }

    bool contains(int point) const {
        return (words[point / 64] >> (point % 64)) & 1;
    }

    bool intersects(const PointMask& other) const {
        return ((words[0] & other.words[0]) | (words[1] & other.words[1]) |
                (words[2] & other.words[2])) != 0;
    }

    bool lex_less(const PointMask& other) const {
        for (int i = 0; i < 3; ++i) {
            const auto difference = words[i] ^ other.words[i];
            if (difference) {
                // For equally sized sets, the set with the first differing
                // point has the lexicographically smaller sorted list.
                return (words[i] & (difference & -difference)) != 0;
            }
        }
        return false;
    }
};

struct Candidate {
    DistanceMask extra;
    int point;
};

struct AffineMap {
    std::array<std::uint8_t, max_modulus> image{};
    std::vector<std::uint8_t> preimage;
    PointMask below_third;
    int at_third = 0;
};

class Search {
public:
    Search(int q, bool canonical, bool list_leaves)
        : q(q), modulus(q * q + q + 1), canonical(canonical), list_leaves(list_leaves),
          distance(modulus, std::vector<DistanceMask>(modulus)),
          maps(modulus, std::vector<AffineMap>(modulus)) {
        for (int a = 0; a < modulus; ++a) {
            for (int b = a + 1; b < modulus; ++b) {
                const int gap = b - a;
                distance[a][b] = distance[b][a] =
                    DistanceMask{1} << (std::min(gap, modulus - gap) - 1);
            }
        }
        if (canonical) {
            for (int a = 0; a < modulus; ++a) {
                for (int step = 1; step < modulus; ++step) {
                    if (std::gcd(step, modulus) != 1) {
                        continue;
                    }
                    auto& map = maps[a][(a + step) % modulus];
                    map.preimage.resize(modulus);
                    for (int value = 0, point = a; value < modulus; ++value) {
                        map.image[point] = value;
                        map.preimage[value] = point;
                        point = (point + step) % modulus;
                    }
                }
            }
        }
    }

    void run() {
        marks[0] = 0;
        marks[1] = 1;
        PointMask points;
        points.insert(0);
        points.insert(1);
        const auto used = distance[0][1];
        int count = 0;
        for (int x = 2; x < modulus; ++x) {
            const auto left = distance[x][0];
            const auto right = distance[x][1];
            if (left != right && !((left | right) & used)) {
                candidates[2][count++] = {left | right, x};
            }
        }
        visit(2, count, used, points);
        std::cout << "q=" << q << " modulus=" << modulus
                  << " mode=" << (canonical ? "canonical" : "anchored")
                  << " nodes=" << nodes << " leaves=" << leaves
                  << " anchored_total=" << total << " anchored_extendible=" << extendible;
        if (!counterexample.empty()) {
            std::cout << " counterexample=";
            for (std::size_t i = 0; i < counterexample.size(); ++i) {
                std::cout << (i ? "," : "") << counterexample[i];
            }
        }
        std::cout << std::endl;
    }

private:
    void set_third(int third) {
        for (auto& row : maps) {
            for (auto& map : row) {
                if (map.preimage.empty()) {
                    continue;
                }
                map.below_third = {};
                for (int value = 2; value < third; ++value) {
                    map.below_third.insert(map.preimage[value]);
                }
                map.at_third = map.preimage[third];
            }
        }
    }

    bool is_canonical(int size, const PointMask& points) const {
        for (int i = 0; i < size; ++i) {
            for (int j = 0; j < size; ++j) {
                if (i == j || (i == 0 && j == 1)) {
                    continue;
                }
                const auto& map = maps[marks[i]][marks[j]];
                if (map.preimage.empty()) {
                    continue;
                }
                if (points.intersects(map.below_third)) {
                    return false;
                }
                if (size > 3 && points.contains(map.at_third)) {
                    PointMask image;
                    for (int k = 0; k < size; ++k) {
                        image.insert(map.image[marks[k]]);
                    }
                    if (image.lex_less(points)) {
                        return false;
                    }
                }
            }
        }
        return true;
    }

    int anchored_images() const {
        if (!canonical) {
            return 1;
        }
        std::set<std::vector<int>> images;
        for (int i = 0; i < q; ++i) {
            for (int j = 0; j < q; ++j) {
                const auto& map = maps[marks[i]][marks[j]];
                if (map.preimage.empty()) {
                    continue;
                }
                std::vector<int> image;
                for (int k = 0; k < q; ++k) {
                    image.push_back(map.image[marks[k]]);
                }
                std::sort(image.begin(), image.end());
                images.insert(std::move(image));
            }
        }
        return static_cast<int>(images.size());
    }

    std::optional<int> find_extension(DistanceMask used, const PointMask& points) const {
        for (int x = 0; x < modulus; ++x) {
            if (points.contains(x)) {
                continue;
            }
            auto used_with_x = used;
            for (int j = 0; j < q; ++j) {
                const auto bit = distance[x][marks[j]];
                if (used_with_x & bit) {
                    break;
                }
                if (j + 1 == q) {
                    return x;
                }
                used_with_x |= bit;
            }
        }
        return std::nullopt;
    }

    void record_leaf(DistanceMask used, const PointMask& points) {
        ++leaves;
        const int weight = anchored_images();
        total += weight;
        const auto extension = find_extension(used, points);
        if (extension) {
            extendible += weight;
        } else if (counterexample.empty()) {
            counterexample.assign(marks.begin(), marks.begin() + q);
        }
        if (list_leaves) {
            std::cout << "marks=";
            for (int i = 0; i < q; ++i) {
                std::cout << (i ? "," : "") << marks[i];
            }
            std::cout << " anchored_images=" << weight
                      << " extension=" << extension.value_or(-1) << '\n';
        }
    }

    void visit(int size, int count, DistanceMask used, const PointMask& points) {
        ++nodes;
        for (int i = 0; i + q - size <= count; ++i) {
            const auto [extra, x] = candidates[size][i];
            const auto next_used = used | extra;
            auto next_points = points;
            next_points.insert(x);
            marks[size] = x;
            if (canonical && size == 2) {
                set_third(x);
            }
            if (canonical && !is_canonical(size + 1, next_points)) {
                continue;
            }
            if (size + 1 == q) {
                record_leaf(next_used, next_points);
                continue;
            }
            int next_count = 0;
            for (int j = i + 1; j < count; ++j) {
                const auto [other_extra, y] = candidates[size][j];
                const auto bit = distance[x][y];
                if (!(extra & other_extra) && !(bit & (next_used | other_extra))) {
                    candidates[size + 1][next_count++] = {other_extra | bit, y};
                }
            }
            if (next_count >= q - size - 1) {
                visit(size + 1, next_count, next_used, next_points);
            }
        }
    }

    int q;
    int modulus;
    bool canonical;
    bool list_leaves;
    std::vector<std::vector<DistanceMask>> distance;
    std::vector<std::vector<AffineMap>> maps;
    std::array<int, max_q> marks{};
    std::array<std::array<Candidate, max_modulus>, max_q> candidates{};
    std::uint64_t nodes = 0;
    std::uint64_t leaves = 0;
    std::uint64_t total = 0;
    std::uint64_t extendible = 0;
    std::vector<int> counterexample;
};

int main(int argc, char** argv) {
    if ((argc != 3 && argc != 4) ||
        (std::string(argv[1]) != "anchored" && std::string(argv[1]) != "canonical") ||
        (argc == 4 && std::string(argv[3]) != "--list")) {
        std::cerr << "usage: search (anchored|canonical) q [--list]\n";
        return 2;
    }
    const std::string q_arg(argv[2]);
    if (q_arg.empty() || q_arg.size() > 2 ||
        q_arg.find_first_not_of("0123456789") != std::string::npos) {
        return 2;
    }
    const int q = std::stoi(q_arg);
    if (q < 3 || q > max_q) {
        return 2;
    }
    Search(q, std::string(argv[1]) == "canonical", argc == 4).run();
}

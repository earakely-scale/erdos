#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>

namespace {
constexpr int max_v = 271;
constexpr int max_k = 16;

struct Mask {
    uint64_t words[3]{};

    bool contains(int d) const {
        return (words[d / 64] >> (d % 64)) & 1;
    }
    void add(int d) {
        words[d / 64] |= uint64_t{1} << (d % 64);
    }
    bool intersects(const Mask& other) const {
        return ((words[0] & other.words[0]) | (words[1] & other.words[1])
                | (words[2] & other.words[2])) != 0;
    }
    Mask operator|(const Mask& other) const {
        return {{words[0] | other.words[0], words[1] | other.words[1],
                 words[2] | other.words[2]}};
    }
};

struct Candidate {
    uint16_t mark;
    Mask incident;
};

class Search {
public:
    Search(int modulus, int order, int first_third, int last_third)
        : v(modulus), k(order), first_third(first_third), last_third(last_third) {
        int units = 0;
        for (int x = 1; x < v; ++x) {
            if (std::gcd(x, v) != 1) continue;
            ++units;
            for (int j = 1; j < v; ++j) {
                if (x * j % v == 1) inverse[x] = j;
            }
        }
        if (k * (k - 1) <= v - 1 - units) {
            throw std::runtime_error("counting does not force a unit difference");
        }
        for (int a = 0; a < v; ++a) {
            for (int b = 0; b < v; ++b) {
                int diff = (b - a + v) % v;
                difference[a][b] = diff;
                distance[a][b] = std::min(diff, v - diff);
            }
        }
        for (int a = 1; a < v; ++a) {
            for (int b = a + 1; b < v; ++b) {
                const std::array<int, 3> marks{0, a, b};
                int lowest = v;
                for (int x : marks) {
                    for (int y : marks) {
                        int mult = inverse[difference[x][y]];
                        if (!mult) continue;
                        int z = a + b - x - y;
                        lowest = std::min(lowest, mult * difference[x][z] % v);
                    }
                }
                third[a][b] = lowest;
            }
        }
    }

    bool run() {
        chosen[0] = 0;
        chosen[1] = 1;
        std::array<Candidate, max_v> pool;
        int count = 0;
        for (int x = 2; x < v; ++x) {
            int a = distance[0][x];
            int b = distance[1][x];
            if (a == b || a == 1 || b == 1 || 2 * a == v || 2 * b == v) continue;
            Candidate item{static_cast<uint16_t>(x), {}};
            item.incident.add(a);
            item.incident.add(b);
            pool[count++] = item;
        }
        Mask used;
        used.add(1);
        if (enumerate(2, used, pool.data(), count)) {
            std::cout << v;
            for (int i = 0; i < k; ++i) std::cout << ' ' << chosen[i];
            std::cout << std::endl;
            return true;
        }
        std::cout << v << " exhausted " << nodes << std::endl;
        return false;
    }

private:
    int v, k, first_third, last_third;
    uint64_t nodes = 0;
    // All recursive calls share immutable lookup tables.
    uint16_t difference[max_v][max_v]{};
    uint16_t distance[max_v][max_v]{};
    uint16_t third[max_v][max_v]{};
    int inverse[max_v]{};
    int chosen[max_k]{};
    bool present[max_v]{true, true};
    uint16_t third_preimage[max_v][max_v]{};

    bool can_append(int depth, int x) const {
        int threshold = depth == 2 ? x : chosen[2];
        // A smaller third mark would have to be 2, which repeats distance 1.
        if (threshold == 3) return true;
        for (int i = 0; i < depth; ++i) {
            for (int j = i + 1; j < depth; ++j) {
                int a = chosen[j] - chosen[i];
                int b = x - chosen[i];
                if (third[a][b] < threshold) return false;
            }
        }
        return true;
    }

    // Only maps taking two current marks to 0 and 1 can improve the prefix.
    bool canonical(int depth) const {
        std::array<int, max_k> image;
        for (int i = 0; i < depth; ++i) {
            for (int j = 0; j < depth; ++j) {
                int mult = inverse[difference[chosen[i]][chosen[j]]];
                if (!mult || (i == 0 && j == 1) ||
                    !present[third_preimage[chosen[i]][chosen[j]]]) continue;
                int n = 0;
                for (int a = 0; a < depth; ++a) {
                    if (a == i || a == j) continue;
                    int value = mult * difference[chosen[i]][chosen[a]] % v;
                    image[n++] = value;
                }
                std::sort(image.begin(), image.begin() + (depth - 2));
                if (std::lexicographical_compare(image.begin(), image.begin() + (depth - 2),
                                                 chosen + 2, chosen + depth)) return false;
            }
        }
        return true;
    }

    int gap_bound(int gaps, const Mask& used) const {
        int sum = 0;
        int limit = (v - 1) / 2;
        for (int x = 1; x <= limit && gaps; ++x) {
            if (used.contains(x)) continue;
            sum += x;
            --gaps;
        }
        return gaps ? v + 1 : sum;
    }

    bool compatible(const Candidate& a, const Candidate& b, const Mask& used) const {
        const int d = distance[a.mark][b.mark];
        return 2 * d != v && !used.contains(d) && !a.incident.contains(d) &&
               !b.incident.contains(d) && !a.incident.intersects(b.incident);
    }

    bool can_color_with_fewer(int needed, const Mask& used,
                              const Candidate* pool, int count) const {
        constexpr int capacity = 64;
        if (needed < 3 || count > capacity || count > 3 * needed + 5) return false;
        int color[capacity];
        int color_count = 0;
        for (int i = 0; i < count; ++i) {
            uint64_t forbidden = 0;
            for (int j = 0; j < i; ++j) {
                if (!compatible(pool[i], pool[j], used)) continue;
                forbidden |= uint64_t{1} << color[j];
            }
            color[i] = std::countr_one(forbidden);
            color_count = std::max(color_count, color[i] + 1);
            if (color_count == needed) return false;
        }
        return true;
    }

    bool enumerate(int depth, const Mask& used, const Candidate* pool, int count) {
        ++nodes;
        if (nodes % 1000000 == 0) {
            std::cerr << "v=" << v << " third=" << chosen[2] << " nodes=" << nodes << std::endl;
        }
        if (depth == k) return true;
        if (can_color_with_fewer(k - depth, used, pool, count)) return false;
        std::array<Candidate, max_v> next;
        for (int i = 0; i <= count - (k - depth); ++i) {
            const Candidate& item = pool[i];
            int x = item.mark;
            if (depth == 2 && (x < first_third || x > last_third)) continue;
            if (!can_append(depth, x)) continue;
            const Mask new_used = used | item.incident;
            // There are k-depth cyclic gaps from x forwards to 0, each with a fresh distance.
            // If x is the final mark, its wrap gap (x,0) is already accounted for.
            // With more marks, (x,0) will not be a gap and both of its directions are unavailable.
            if (depth + 1 < k && gap_bound(k - depth, new_used) > v - x) continue;
            int next_count = 0;
            for (int j = i + 1; j < count; ++j) {
                const Candidate& other = pool[j];
                if (!compatible(item, other, used)) continue;
                next[next_count] = other;
                next[next_count++].incident.add(distance[x][other.mark]);
            }
            if (next_count < k - depth - 1) continue;
            chosen[depth] = x;
            if (depth == 2) {
                for (int a = 0; a < v; ++a) {
                    for (int b = 0; b < v; ++b) {
                        third_preimage[a][b] = (a + x * difference[a][b]) % v;
                    }
                }
            }
            present[x] = true;
            const bool viable = depth < 3 || canonical(depth + 1);
            if (viable && enumerate(depth + 1, new_used, next.data(), next_count)) return true;
            present[x] = false;
            if (depth == 2 || (depth == 3 && viable)) {
                std::cerr << "v=" << v << " third=" << chosen[2];
                if (depth == 3) std::cerr << " fourth=" << x;
                std::cerr << " nodes=" << nodes << std::endl;
            }
        }
        return false;
    }
};
}  // namespace

int main(int argc, char** argv) {
    if (argc < 3 || argc > 5) {
        throw std::runtime_error("usage: exhaust modulus order [first-third [last-third]]");
    }
    int modulus = std::stoi(argv[1]);
    int order = std::stoi(argv[2]);
    if (modulus < 7 || modulus > max_v || order < 3 || order > max_k) {
        throw std::runtime_error("unsupported modulus or order");
    }
    const int first_third = argc >= 4 ? std::stoi(argv[3]) : 3;
    const int last_third = argc == 5 ? std::stoi(argv[4]) : modulus - 1;
    if (first_third < 3 || first_third > last_third || last_third >= modulus) {
        throw std::runtime_error("third-mark range must lie in 3..modulus-1");
    }
    if (order * (order - 1) > modulus - 1) {
        std::cout << modulus << " exhausted 0" << std::endl;
        return 1;
    }
    Search search(modulus, order, first_third, last_third);
    return search.run() ? 0 : 1;
}

// Exact finite certificates in OMEGA4.md. Only the C++20 standard library is used.
#include <algorithm>
#include <bit>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <map>
#include <set>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using Mask = unsigned;

struct Geometry {
    int n;
    bool cycle;
    Mask size, full;

    Geometry(int vertices, bool closed)
        : n(vertices), cycle(closed), size(1u << n), full(size - 1) {}

    Mask from_left(Mask m) const {
        return ((m << 1) & full) | (cycle ? m >> (n - 1) : 0);
    }
    Mask from_right(Mask m) const {
        return (m >> 1) | (cycle ? (m & 1) << (n - 1) : 0);
    }
    bool contains_run(Mask m, int length) const {
        Mask consecutive = m;
        for (int k = 1; k < length; ++k) consecutive = m & from_right(consecutive);
        return consecutive != 0;
    }
    bool is_representative(Mask m) const {
        Mask reverse = 0;
        for (int i = 0; i < n; ++i) reverse = (reverse << 1) | ((m >> i) & 1);
        Mask forward = m;
        for (int i = 0; i < n; ++i) {
            if (std::min(forward, reverse) < m) return false;
            forward = from_left(forward);
            reverse = from_left(reverse);
        }
        return true;
    }
};

struct Candidate {
    Mask chosen, neither, only_left, only_right, replaceable_center;
};

struct Pattern {
    Mask doubles;
    std::vector<Mask> splits;
    int words = 0, failures = 0;
    int smallest = std::numeric_limits<int>::max();
    Mask witness = 0;

    Pattern(Mask d, Mask ones) : doubles(d) {
        for (Mask s = ones;; s = (s - 1) & ones) {
            splits.push_back(s);
            if (!s) break;
        }
    }
};

// Compute U(Y), a superset of every possible restriction of f(Y) to the window.
// At a path endpoint the exterior is unknown. Only test exchanges whose whole
// neighbourhood lies in the window.
class Envelope {
    const Geometry& g;
    std::vector<Candidate> candidates;
    std::vector<Mask> both_neighbors, possible;
public:
    std::vector<Mask> h;

    explicit Envelope(const Geometry& graph)
        : g(graph), both_neighbors(g.size), possible(g.size), h(g.size) {
        Mask interior = g.from_left(g.full) & g.from_right(g.full);
        Mask distance_two = g.from_left(interior) & g.from_right(interior);
        for (Mask m = 0; m < g.size; ++m) {
            Mask left = g.from_left(m), right = g.from_right(m);
            both_neighbors[m] = left & right;
            if (left & m) continue;
            Mask outside = interior & ~m;
            candidates.push_back({m, outside & ~(left | right),
                                  outside & left & ~right, outside & right & ~left,
                                  distance_two & m & ~(g.from_left(left) | g.from_right(right))});
        }
    }

    void compute(Mask up) {
        std::fill(possible.begin(), possible.end(), 0);
        for (const auto& c : candidates) {
            // Each forbidden available vertex would improve c by addition or by
            // replacing its sole chosen neighbour. The second test replaces a
            // chosen centre by its two available neighbours, using nondominance.
            Mask forbidden = c.neither | (c.only_left & g.from_left(up))
                                       | (c.only_right & ~up);
            Mask free = g.full & ~(c.chosen | forbidden);
            for (Mask extra = free;; extra = (extra - 1) & free) {
                Mask y = c.chosen | extra;
                if (!(both_neighbors[y] & c.replaceable_center)) possible[y] |= c.chosen;
                if (!extra) break;
            }
        }
        for (Mask y = 0; y < g.size; ++y) {
            Mask forced = 0;
            for (int i = 0; i < g.n; ++i) {
                Mask bit = 1u << i;
                forced |= possible[y | bit] & bit;
            }
            h[y] = forced;
        }
    }
};

// All costs and margins are numerators with denominator the number of splits.
// A nonnegative margin certifies the odd-cycle inequality.
int certificate(const Geometry& g, const std::vector<Mask>& h, const Pattern& e,
                std::vector<Mask>& cap) {
    int count = static_cast<int>(e.splits.size());
    std::vector<int> hits(g.n), slack;
    for (Mask s : e.splits) {
        Mask k = h[e.doubles | s] & h[g.full ^ s];
        cap[s] = k;
        while (k) {
            ++hits[std::countr_zero(k)];
            k &= k - 1;
        }
    }
    if (g.cycle) {
        int direct = (g.n / 2) * count - std::accumulate(hits.begin(), hits.end(), 0);
        if (direct >= 0) return direct;
    }

    int edges = g.cycle ? g.n : g.n - 1;
    for (int i = 0; i < edges; ++i) {
        int j = (i + 1) % g.n;
        Mask edge = (1u << i) | (1u << j);
        int unpaired = 0;
        for (Mask s : e.splits) {
            if (cap[s] & edge) continue;
            if ((e.doubles & edge) || !(s & edge) || (s & edge) == edge ||
                    (cap[s ^ edge] & edge) != edge) ++unpaired;
        }
        slack.push_back(std::max(unpaired, count - hits[i] - hits[j]));
    }
    int best = std::accumulate(slack.begin(), slack.end(), 0) - count;
    for (int start = 0; start < g.n; ++start) {
        int length = g.cycle ? g.n : g.n - start;
        // Tile each prefix of this interval by single vertices and adjacent pairs.
        int prev2 = 0, prev = 0;
        for (int len = 1; len <= length; ++len) {
            int last = (start + len - 1) % g.n;
            int cost = prev + hits[last];
            if (len >= 2) {
                int edge = (last + g.n - 1) % g.n;
                cost = std::min(cost, prev2 + count - slack[edge]);
            }
            if (len % 2) best = std::max(best, (len / 2) * count - cost);
            prev2 = prev;
            prev = cost;
        }
    }
    return best;
}

using Cases = std::set<std::pair<Mask, Mask>>;  // (upward edges, double-copy vertices)

bool eligible(const Geometry& g, Mask word, Mask d) {
    Mask interior = g.from_left(g.full) & g.from_right(g.full);
    Mask peaks = g.from_left(word) & ~word & interior;
    return !(peaks & d) && !g.contains_run(d, 3) &&
           (!g.cycle || (word != 0 && word != g.full));
}

Cases initial_windows() {
    Geometry g(14, false);
    Cases cases;
    for (Mask d = 0; d < g.size; ++d) {
        if (d & (15u << 5) || g.contains_run(d, 3)) continue;
        for (Mask word = 0; word < g.size / 2; ++word)
            if (eligible(g, word, d)) cases.emplace(word, d);
    }
    return cases;
}

Cases extensions(const Cases& parents, int old_n, bool close_cycle) {
    Geometry g(old_n + (close_cycle ? 1 : 2), close_cycle);
    Cases cases;
    for (auto [word, d] : parents) {
        // On a path prepend and append a vertex. To close a cycle, append a single
        // vertex adjacent to both old ends. In both cases two new edge signs vary.
        for (Mask ends = 0; ends < (close_cycle ? 2u : 4u); ++ends) {
            Mask next_d = close_cycle ? d | (ends << old_n)
                                      : (d << 1) | (ends & 1) | ((ends >> 1) << (old_n + 1));
            for (Mask signs = 0; signs < 4; ++signs) {
                Mask next_word = close_cycle ? word | (signs << (old_n - 1))
                                 : (word << 1) | (signs & 1) | ((signs >> 1) << old_n);
                if (eligible(g, next_word, next_d)) cases.emplace(next_word, next_d);
            }
        }
    }
    return cases;
}

Cases test_windows(const Geometry& g, const Cases& cases) {
    std::map<Mask, Pattern> patterns;
    Cases failures;
    Envelope envelope(g);
    std::vector<Mask> cap(g.size);
    Mask last_word = g.size;
    int orientations = 0, smallest = std::numeric_limits<int>::max();
    for (auto [word, d] : cases) {
        if (word != last_word) {
            envelope.compute(word);
            last_word = word;
            ++orientations;
        }
        auto it = patterns.try_emplace(d, d, g.full ^ d).first;
        int margin = certificate(g, envelope.h, it->second, cap);
        smallest = std::min(smallest, margin);
        if (margin < 0) {
            failures.emplace(word, d);
            std::cout << "extend " << g.n << " " << word << " " << d << " " << margin << '\n';
        }
    }
    std::cout << (g.cycle ? "closure" : "window") << " n=" << g.n
              << " orientations=" << orientations << " masks=" << patterns.size()
              << " cases=" << cases.size() << " uncertified=" << failures.size()
              << " min_numerator=" << smallest << '\n';
    return failures;
}

int main(int argc, char** argv) {
    if (argc == 2 && std::string(argv[1]) == "windows") {
        Cases first = test_windows(Geometry(14, false), initial_windows());
        Cases second = test_windows(Geometry(16, false), extensions(first, 14, false));
        Cases closed = test_windows(Geometry(17, true), extensions(second, 16, true));
        Cases last = test_windows(Geometry(18, false), extensions(second, 16, false));
        return closed.empty() && last.empty() ? 0 : 1;
    }
    if (argc != 3 || (std::string(argv[1]) != "path" && std::string(argv[1]) != "cycle")) {
        std::cerr << "usage: omega4_census windows | (path|cycle) vertex-count\n";
        return 2;
    }
    bool cycle = std::string(argv[1]) == "cycle";
    int n = std::atoi(argv[2]);
    if (n < 5 || n > 17 || (cycle && n % 2 == 0)) return 2;
    Geometry g(n, cycle);
    std::vector<Pattern> patterns;
    if (!cycle) {
        patterns.emplace_back(0, g.full);
    } else {
        for (Mask d = 0; d < g.size; ++d) {
            Mask ones = g.full ^ d;
            if (!g.contains_run(d, 3) && g.contains_run(ones, 4) && g.is_representative(d))
                patterns.emplace_back(d, ones);
        }
    }

    Envelope envelope(g);
    std::vector<Mask> cap(g.size);
    Mask end = cycle ? g.size : g.size / 2;
    int orientations = 0;
    for (Mask word = 0; word < end; ++word) {
        if (cycle && (!word || word == g.full)) continue;
        ++orientations;
        envelope.compute(word);
        Mask peaks = g.from_left(word) & ~word & g.full;
        for (auto& e : patterns) {
            if (cycle && (peaks & e.doubles)) continue;
            int margin = certificate(g, envelope.h, e, cap);
            ++e.words;
            if (margin < 0) ++e.failures;
            if (margin < e.smallest) {
                e.smallest = margin;
                e.witness = word;
            }
        }
    }
    int pairs = 0, failures = 0;
    std::cout << argv[1] << " n=" << n << " orientations=" << orientations
              << " pattern_representatives=" << patterns.size() << '\n';
    for (const auto& e : patterns) {
        if (!e.words) throw std::logic_error("empty orientation class");
        pairs += e.words;
        failures += e.failures;
        std::cout << "D=" << e.doubles << " words=" << e.words
                  << " failures=" << e.failures << " min_margin=" << e.smallest
                  << "/" << e.splits.size() << " first_word=" << e.witness << '\n';
    }
    std::cout << "pattern_orientation_pairs=" << pairs << " uncertified=" << failures << '\n';
    return failures ? 1 : 0;
}

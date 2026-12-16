// Eleven-vertex version of s7_prefix10.cpp, with a fail-fast check and a tree-cost pilot.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <cmath>
#include <ctime>
#include <iostream>
#include <random>
#include <string>
#include <unordered_map>
#include <vector>

#ifdef NDEBUG
#error "The checker requires assertions."
#endif

using Mask = uint16_t;
using Count = uint64_t;
constexpr int max_n = 11, max_m = 19, max_inputs = 1 << max_n;
static_assert(max_n + max_m < 32);  // A candidate bit is either a vertex or an edge.
static int pc(unsigned x) { return __builtin_popcount(x); }
static int first(unsigned x) { return __builtin_ctz(x); }

struct Counts {
    Count orders = 0, prefixes = 0, pairs = 0;
    void add(const Counts &c) {
        orders += c.orders;
        prefixes += c.prefixes;
        pairs += c.pairs;
    }
};
struct Move { Mask x, pivots; };
struct Branch {
    int edge, added;  // added is nonzero exactly at a stopping edge
    Counts counts;
    std::vector<Move> moves;
};
struct Node {
    Counts counts;
    std::vector<Branch> children;
    bool built = false;
};

struct SavedSubtree {
    int used = -1, zero = 0;
    Count visits = 0, refined = 0, proper_nodes = 0, proper_pairs = 0;
    std::vector<Mask> pivots;
};

// Each outstanding input T has a reward for the first candidate contained in T.
struct RewardRow {
    unsigned eligible = 0, optimal = 0;
    uint8_t peak = 0;
    std::array<uint8_t, max_n + max_m> reward{};
};

static int minimum_loss(const std::vector<RewardRow> &rows, unsigned used,
                        std::unordered_map<unsigned, int> &memo) {
    auto found = memo.find(used);
    if (found != memo.end()) return found->second;
    unsigned eligible = 0, penalized = 0;
    for (const auto &r : rows) {
        if (r.eligible & used) continue;
        eligible |= r.eligible;
        penalized |= r.eligible & ~r.optimal;
    }
    if (!eligible) return 0;
    // These choices can move to the front together. Every row they cover attains its peak.
    unsigned free = eligible & ~penalized;
    if (free) return minimum_loss(rows, used | free, memo);
    int best = 4 * max_inputs * max_n;
    for (unsigned choices = eligible; choices; choices &= choices - 1) {
        int j = first(choices);
        unsigned bit = 1u << j;
        int loss = 0;
        for (const auto &r : rows)
            if (!(r.eligible & used) && (r.eligible & bit)) loss += r.peak - r.reward[j];
        if (loss < best) best = std::min(best, loss + minimum_loss(rows, used | bit, memo));
    }
    memo.emplace(used, best);
    return best;
}

class Search {
    int n, m, group, full, all_edges;
    std::array<Mask, max_m> edge{};
    std::vector<int> fixed, nonminimal, stabilizer;
    std::array<Count, max_m + 1> factorial{};
    std::array<bool, max_inputs> nonbip{};
    std::array<int, max_inputs> inside{}, present{};
    int neighbours[max_inputs][max_n]{};
    std::vector<Node> nodes;
    std::array<Mask, max_inputs> win{}, pivot{};
    std::vector<int> order;
    Counts checked;
    Count refined = 0, failed = 0, visits = 0;
    bool stop_at_candidate = false;
    int first_edge = -1;
    int second_edge = -1;
    std::unordered_map<int, std::vector<Mask>> mixed_inputs;
    std::vector<SavedSubtree> cache;
    bool project_prefixes = false;
    Count proper_nodes = 0, proper_pairs = 0;
    std::unordered_map<int, std::vector<Mask>> inactive_inputs;
    std::array<Mask, max_inputs> adjacent{}, positive{}, twice{};
    std::vector<Mask> outstanding;

    int endpoints(int used) const {
        int support = 0;
        for (int bits = used; bits; bits &= bits - 1) support |= edge[first(bits)];
        return support;
    }

    // Restrict a split to the endpoints of the listed edges. Only a mixed
    // split needs its active side's pivot mask in the subtree signature.
    const std::vector<Mask> &mixed_sides(int used) {
        auto [entry, fresh] = mixed_inputs.try_emplace(used);
        if (fresh) {
            int support = endpoints(used);
            for (int y = support;; y = (y - 1) & support) {
                int x = support ^ y;
                if (!(inside[y] & used) && (inside[x] & used)) entry->second.push_back(x);
                if (!y) break;
            }
        }
        return entry->second;
    }

    SavedSubtree &cache_entry(int used, int zero, const std::vector<Mask> &sides) {
        uint64_t h = uint64_t(used) * 0x9e3779b97f4a7c15ULL + zero;
        for (Mask x : sides) h = (h ^ pivot[x]) * 0x100000001b3ULL;
        return cache[(h ^ (h >> 32)) & (cache.size() - 1)];
    }

    void request(Mask t, Mask vertices) {
        if (!vertices) return;
        if (!positive[t]) outstanding.push_back(t);
        // For fixed (t,v) the inactive y is t or t without v, so the weight is at most two.
        assert(!(twice[t] & vertices));
        twice[t] |= positive[t] & vertices;
        positive[t] |= vertices;
    }

    // Allow each unresolved input to choose its own best projected winner.
    int row_bound(int used, int support, int shared, int coarse) {
        auto [entry, fresh] = inactive_inputs.try_emplace(used);
        if (fresh) {
            for (int y = support;; y = (y - 1) & support) {
                if (!(inside[y] & used)) entry->second.push_back(y);
                if (!y) break;
            }
        }
        int allowance = 0;
        for (Mask y : entry->second) {
            if ((y & shared) != shared) continue;
            int x = (support ^ y) | shared;
            if (!win[x]) continue;
            Mask q = pivot[x] & y;
            allowance += present[q];
            request(y, q);
            for (unsigned bits = win[x] & ~y; bits; bits &= bits - 1) {
                Mask v = bits & -bits, t = y | v;
                if (!win[t]) {
                    ++allowance;
                    request(t, v);
                }
                // An active t=y union {v} has v in its winner. Its forced
                // reward cancels the same unit in the coarse mixed allowance.
            }
        }
        for (Mask t : outstanding) {
            Mask p = positive[t], d = twice[t];
            int peak = 1;
            if (inside[d]) peak = 4;
            else if (adjacent[d] & p) peak = 3;
            else if (d || inside[p]) peak = 2;
            allowance -= peak;
            positive[t] = twice[t] = 0;
        }
        outstanding.clear();
        return std::min(coarse, coarse - 2 * allowance);
    }

    std::vector<Move> new_winners(int used, int j) const {
        std::vector<Move> moves;
        int e = edge[j], rest = full ^ e;
        for (int s = rest;; s = (s - 1) & rest) {
            int x = s | e;
            if (!(inside[x] & used)) {
                int p = e;
                // An absent vertex pivots exactly when it completes an earlier edge into x.
                for (int v = 0; v < n; ++v)
                    if (neighbours[x][v] & used) p |= 1 << v;
                moves.push_back({Mask(x), Mask(p)});
            }
            if (s == 0) break;
        }
        return moves;
    }

    const Node &build(int used, int support) {
        Node &node = nodes[used];
        if (node.built) return node;
        node.built = true;
        int forbidden = used;
        for (int a = 0; a < group; ++a)
            if (!(used & ~fixed[a])) forbidden |= nonminimal[a];
        for (int choices = all_edges & ~forbidden; choices; choices &= choices - 1) {
            int j = first(choices), next = used | (1 << j), enlarged = support | edge[j];
            if (!used && first_edge >= 0 && j != first_edge) continue;
            if (second_edge >= 0 && used == (1 << first_edge) && j != second_edge) continue;
            int added = 0;
            Counts counts;
            if (enlarged == full) {
                added = full ^ support;
                counts = {factorial[m - pc(next)] * (group / stabilizer[next]),
                          1, Count(1) << pc(added)};
            } else if (!nonbip[enlarged]) {
                counts = build(next, enlarged).counts;
            }
            if (counts.prefixes) {
                node.counts.add(counts);
                node.children.push_back({j, added, counts, new_winners(used, j)});
            }
        }
        return node;
    }

    void activate(const std::vector<Move> &moves, int j) {
        for (auto [x, p] : moves) {
            assert(!win[x]);
            win[x] = edge[j];
            pivot[x] = p;
        }
    }
    void undo(const std::vector<Move> &moves) {
        for (auto move : moves) win[move.x] = pivot[move.x] = 0;
    }

    // Only splits with a newly active copy change. Each unordered pair has two orientations.
    int numerator(int previous_zero, const std::vector<Move> &moves, int j, int shared) const {
        assert(previous_zero % (1 << pc(shared)) == 0);
        int total = previous_zero >> pc(shared);
        for (auto [x, p] : moves) {
            if ((x & shared) != shared) continue;
            int y = (full ^ x) | shared;
            bool other_new = win[y] == edge[j];
            if (other_new && y < x) continue;
            int before = 4;
            if (win[y] && !other_new) before = pc(win[y] & ~x) + present[pivot[y] & x];
            int after = win[y] ? pc(p & pivot[y]) : pc(edge[j] & ~y) + present[p & y];
            assert(after <= before);
            total += (x == y ? 1 : 2) * (after - before);
        }
        return total;
    }

    int tail_bound(int shared, int coarse) const {
        int fixed_sum = 0, inactive = 0, mixed = 0, forced = 0;
        std::array<int, max_inputs> row_index{};
        std::vector<int> inputs;
        std::vector<std::array<uint8_t, max_n>> weights;
        int rest = full ^ shared;
        for (int s = rest;; s = (s - 1) & rest) {
            int x = s | shared, y = full ^ s;
            if (win[x] && win[y]) fixed_sum += pc(pivot[x] & pivot[y]);
            else if (!win[x] && !win[y]) ++inactive;
            else if (win[x]) {
                mixed += pc(win[x] & ~y) + present[pivot[x] & y];
                for (unsigned v = pivot[x]; v; v &= v - 1) {
                    int k = first(v), t = y | (1 << k);
                    if (win[t]) {
                        forced += (win[t] >> k) & 1;
                    } else {
                        if (!row_index[t]) {
                            inputs.push_back(t);
                            weights.push_back({});
                            row_index[t] = int(weights.size());
                        }
                        // For fixed (t,k), y can only be t or t with vertex k removed.
                        ++weights[row_index[t] - 1][k];
                    }
                }
            }
            if (!s) break;
        }
        int base = fixed_sum + 4 * inactive;
        assert(base + 2 * mixed == coarse);
        int upper = 0;
        std::vector<RewardRow> rows;
        for (size_t t = 0; t < inputs.size(); ++t) {
            RewardRow row;
            // No listed edge is eligible on an outstanding input, so it may be included here.
            row.eligible = unsigned(inputs[t]) | (unsigned(inside[inputs[t]]) << n);
            for (unsigned c = row.eligible; c; c &= c - 1) {
                int k = first(c);
                int structure = k < n ? (1 << k) : edge[k - n];
                int score = 0;
                for (int v = structure; v; v &= v - 1) score += weights[t][first(v)];
                row.reward[k] = score;
                if (score > row.peak) {
                    row.peak = score;
                    row.optimal = 0;
                }
                if (score == row.peak) row.optimal |= 1u << k;
            }
            upper += row.peak;
            if (row.eligible != row.optimal) rows.push_back(row);
        }
        std::unordered_map<unsigned, int> memo;
        int optimum = upper - minimum_loss(rows, 0, memo);
        return std::min(coarse, base + 2 * (forced + optimum));
    }

    // The caller has activated this branch. A positive return needs further search.
    int evaluate(const Branch &b, int zero, int used) {
        if (!b.added) {
            int next = numerator(zero, b.moves, b.edge, 0);
            if (next <= 2 * (full + 1)) return 0;
            if (project_prefixes && pc(used) >= 4) {
                int support = endpoints(used), exponent = pc(full ^ support);
                assert(next % (1 << exponent) == 0);
                if (row_bound(used, support, 0, next >> exponent) <= (2 << pc(support))) {
                    ++proper_nodes;
                    proper_pairs += b.counts.pairs;
                    return 0;
                }
            }
            return next;
        }
        for (int i = b.added;; i = (i - 1) & b.added) {
            int coarse = numerator(zero, b.moves, b.edge, i);
            int bound = 2 << pc(full ^ i);
            if (coarse > bound) {
                ++refined;
                int value = project_prefixes ? row_bound(used, full, i, coarse) : coarse;
                if (value > bound) value = tail_bound(i, coarse);
                if (value > bound) {
                    ++failed;
                    std::cout << "candidate " << i << ' ' << value;
                    for (int e : order) std::cout << ' ' << e;
                    std::cout << std::endl;
                    if (stop_at_candidate) std::exit(3);
                }
            }
            if (!i) break;
        }
        return 0;
    }

    void visit(int used, int zero) {
        SavedSubtree *entry = nullptr;
        const std::vector<Mask> *sides = nullptr;
        Count before_visits = visits, before_refined = refined, before_failed = failed;
        Count before_nodes = proper_nodes, before_pairs = proper_pairs;
        if (!cache.empty() && pc(used) >= 5 && nodes[used].counts.prefixes >= 100) {
            sides = &mixed_sides(used);
            entry = &cache_entry(used, zero, *sides);
            // The hash only selects a slot. Verify the complete signature on every hit.
            if (entry->used == used && entry->zero == zero &&
                std::equal(sides->begin(), sides->end(), entry->pivots.begin(),
                           [this](Mask x, Mask value) { return pivot[x] == value; })) {
                checked.add(nodes[used].counts);
                visits += entry->visits;
                refined += entry->refined;
                proper_nodes += entry->proper_nodes;
                proper_pairs += entry->proper_pairs;
                return;
            }
        }
        for (const Branch &b : nodes[used].children) {
            int j = b.edge;
            ++visits;
            order.push_back(j);
            activate(b.moves, j);
            int next = evaluate(b, zero, used | (1 << j));
            if (next) visit(used | (1 << j), next);
            else checked.add(b.counts);
            undo(b.moves);
            order.pop_back();
        }
        if (entry && failed == before_failed) {
            entry->used = used;
            entry->zero = zero;
            entry->visits = visits - before_visits;
            entry->refined = refined - before_refined;
            entry->proper_nodes = proper_nodes - before_nodes;
            entry->proper_pairs = proper_pairs - before_pairs;
            entry->pivots.clear();
            for (Mask x : *sides) entry->pivots.push_back(pivot[x]);
        }
    }

public:
    void read_graph() {
        std::cin >> n >> m >> group;
        assert(0 < n && n <= max_n && 0 < m && m <= max_m && group > 0);
        full = (1 << n) - 1;
        all_edges = (1 << m) - 1;
        for (int j = 0; j < m; ++j) {
            int u, v;
            std::cin >> u >> v;
            assert(0 <= u && u < v && v < n);
            edge[j] = (1 << u) | (1 << v);
            adjacent[1 << u] |= 1 << v;
            adjacent[1 << v] |= 1 << u;
            for (int x = 0; x <= full; ++x) {
                if ((x & edge[j]) == edge[j]) inside[x] |= 1 << j;
                if ((x & edge[j]) == (1 << u)) neighbours[x][v] |= 1 << j;
                if ((x & edge[j]) == (1 << v)) neighbours[x][u] |= 1 << j;
            }
        }
        for (int a = 0; a < group; ++a) {
            int fix = 0, nonmin = 0, images = 0;
            for (int j = 0; j < m; ++j) {
                int image;
                std::cin >> image;
                assert(0 <= image && image < m && !(images & (1 << image)));
                images |= 1 << image;
                if (image == j) fix |= 1 << j;
                if (image < j) nonmin |= 1 << j;
            }
            fixed.push_back(fix);
            nonminimal.push_back(nonmin);
        }
        std::string cycles;
        std::cin >> cycles;
        assert(int(cycles.size()) == full + 1 && cycles[full] == '1');
        for (int x = 0; x <= full; ++x) {
            nonbip[x] = cycles[x] == '1';
            present[x] = (x != 0) + (inside[x] != 0);
            if (pc(x) > 1) adjacent[x] = adjacent[x & -x] | adjacent[x & (x - 1)];
        }
        factorial[0] = 1;
        for (int j = 1; j <= m; ++j) factorial[j] = j * factorial[j - 1];
    }

    Counts prepare() {
        nodes.resize(all_edges + 1);
        stabilizer.resize(all_edges + 1);
        for (int used = 0; used <= all_edges; ++used) {
            for (int f : fixed) stabilizer[used] += !(used & ~f);
            assert(stabilizer[used] && group % stabilizer[used] == 0);
        }
        return build(0, 0).counts;
    }

    void exhaust(bool fail_fast, bool memoize, bool projected, int first_only = -1, int second_only = -1) {
        stop_at_candidate = fail_fast;
        project_prefixes = projected;
        assert(first_only >= -1 && first_only < m);
        first_edge = first_only;
        assert(second_only == -1 || (first_only >= 0 && second_only >= 0 &&
                                      second_only < m && second_only != first_only));
        second_edge = second_only;
        auto start = std::clock();
        if (memoize) cache.resize(1 << 15);
        Counts expected = prepare();
        visit(0, 4 * (full + 1));
        assert(checked.orders == expected.orders && checked.prefixes == expected.prefixes &&
               checked.pairs == expected.pairs);
        double elapsed = double(std::clock() - start) / CLOCKS_PER_SEC;
        std::cout << "counts " << checked.orders << ' ' << checked.prefixes << ' ' << checked.pairs
                  << ' ' << refined << ' ' << failed << ' ' << visits << ' ' << elapsed;
        if (projected) {
            assert(proper_pairs + refined <= checked.pairs && proper_nodes <= visits);
            std::cout << ' ' << proper_nodes << ' ' << proper_pairs;
        }
        std::cout << '\n';
    }

    // Price every immediate branch, then follow one uniformly selected live child.
    // Multiplying its estimate by the number of live children estimates their sum.
    double sample_tree(int used, int zero, std::mt19937 &rng) {
        std::array<const Branch *, max_m> live;
        std::array<int, max_m> numerators;
        int count = 0;
        auto start = std::clock();
        for (const auto &b : nodes[used].children) {
            order.push_back(b.edge);
            activate(b.moves, b.edge);
            int next = evaluate(b, zero, used | (1 << b.edge));
            if (next) {
                live[count] = &b;
                numerators[count++] = next;
            }
            undo(b.moves);
            order.pop_back();
        }
        double local = double(std::clock() - start) / CLOCKS_PER_SEC;
        if (!count) return local;
        int index = std::uniform_int_distribution<int>(0, count - 1)(rng);
        const Branch &b = *live[index];
        order.push_back(b.edge);
        activate(b.moves, b.edge);
        double child = sample_tree(used | (1 << b.edge), numerators[index], rng);
        undo(b.moves);
        order.pop_back();
        return local + count * child;
    }

    void pilot(unsigned seed, int samples) {
        assert(samples >= 2);
        stop_at_candidate = true;
        auto start = std::clock();
        Counts expected = prepare();
        double setup = double(std::clock() - start) / CLOCKS_PER_SEC;
        std::mt19937 rng(seed);
        double mean = 0, squares = 0;
        for (int i = 1; i <= samples; ++i) {
            double cost = sample_tree(0, 4 * (full + 1), rng);
            double delta = cost - mean;
            mean += delta / i;
            squares += delta * (cost - mean);
        }
        double se = std::sqrt(squares / samples / (samples - 1));
        std::cout << "pilot " << expected.orders << ' ' << expected.prefixes << ' '
                  << expected.pairs << ' ' << setup << ' ' << setup + mean << ' ' << se << '\n';
    }

    void probe(bool refine, bool projected = false) {
        int length, shared;
        while (std::cin >> length >> shared) {
            assert(length > 0 && length <= m && 0 <= shared && shared <= full);
            int used = 0, support = 0, zero = 4 * (full + 1), coarse = 0;
            for (int k = 0; k < length; ++k) {
                int j;
                std::cin >> j;
                assert(0 <= j && j < m && !(used & (1 << j)));
                auto moves = new_winners(used, j);
                activate(moves, j);
                if (k + 1 == length) {
                    assert(!(shared & support));
                    coarse = numerator(zero, moves, j, shared);
                } else {
                    zero = numerator(zero, moves, j, 0);
                }
                support |= edge[j];
                used |= 1 << j;
            }
            if (projected) {
                assert(!shared);
                int exponent = pc(full ^ support);
                assert(coarse % (1 << exponent) == 0);
                int scaled = coarse >> exponent;
                std::cout << (scaled > (2 << pc(support)) ? row_bound(used, support, 0, scaled) : scaled);
            } else {
                std::cout << coarse;
                if (refine) std::cout << ' ' << (coarse > (2 << pc(full ^ shared)) ?
                                                    tail_bound(shared, coarse) : coarse);
            }
            std::cout << '\n';
            win.fill(0);
            pivot.fill(0);
        }
    }
};

int main(int argc, char **argv) {
    assert(argc >= 2);
    std::string mode = argv[1];
    bool root = mode == "root" || mode == "memo-root" || mode == "projected-root";
    bool projected = mode == "projected" || mode == "projected-root" || mode == "projected-all";
    assert(argc == 2 || (argc == 4 && mode == "pilot") || ((argc == 3 || argc == 4) && root));
    std::ios::sync_with_stdio(false);
    Search search;
    search.read_graph();
    if (mode == "probe") search.probe(true);
    else if (mode == "table") search.probe(false);
    else if (mode == "prefix-bound") search.probe(false, true);
    else if (mode == "check" || mode == "projected-all") search.exhaust(false, projected, projected);
    else if (mode == "first" || mode == "memo" || mode == "projected")
        search.exhaust(true, mode != "first", projected);
    else if (root && (argc == 3 || argc == 4))
        search.exhaust(true, mode != "root", projected, std::stoi(argv[2]), argc == 4 ? std::stoi(argv[3]) : -1);
    else if (mode == "pilot" && argc == 4)
        search.pilot(std::stoul(argv[2]), std::stoi(argv[3]));
    else return 2;
    return 0;
}

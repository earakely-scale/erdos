// Exact incremental evaluation of the split table and projected-tail recurrence in S7girth7.md.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <ctime>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>

#ifdef NDEBUG
#error "The checker requires assertions."
#endif

using Mask = uint16_t;
using Count = uint64_t;
constexpr int max_n = 10, max_m = 15, max_inputs = 1 << max_n;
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

    void visit(int used, int zero) {
        for (const Branch &b : nodes[used].children) {
            int j = b.edge;
            ++visits;
            order.push_back(j);
            activate(b.moves, j);
            if (b.added) {
                for (int i = b.added;; i = (i - 1) & b.added) {
                    int coarse = numerator(zero, b.moves, j, i);
                    int bound = 2 << pc(full ^ i);
                    if (coarse > bound) {
                        ++refined;
                        int value = tail_bound(i, coarse);
                        if (value > bound) {
                            ++failed;
                            std::cout << "candidate " << i << ' ' << value;
                            for (int e : order) std::cout << ' ' << e;
                            std::cout << '\n';
                        }
                    }
                    if (!i) break;
                }
                checked.add(b.counts);
            } else {
                int next_zero = numerator(zero, b.moves, j, 0);
                if (next_zero <= 2 * (full + 1)) checked.add(b.counts);
                else visit(used | (1 << j), next_zero);
            }
            undo(b.moves);
            order.pop_back();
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
        }
        factorial[0] = 1;
        for (int j = 1; j <= m; ++j) factorial[j] = j * factorial[j - 1];
    }

    void exhaust() {
        auto start = std::clock();
        nodes.resize(all_edges + 1);
        stabilizer.resize(all_edges + 1);
        for (int used = 0; used <= all_edges; ++used) {
            for (int f : fixed) stabilizer[used] += !(used & ~f);
            assert(stabilizer[used] && group % stabilizer[used] == 0);
        }
        Counts expected = build(0, 0).counts;
        visit(0, 4 * (full + 1));
        assert(checked.orders == expected.orders && checked.prefixes == expected.prefixes &&
               checked.pairs == expected.pairs);
        double elapsed = double(std::clock() - start) / CLOCKS_PER_SEC;
        std::cout << "counts " << checked.orders << ' ' << checked.prefixes << ' ' << checked.pairs
                  << ' ' << refined << ' ' << failed << ' ' << visits << ' ' << elapsed << '\n';
    }

    void probe(bool refine) {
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
            std::cout << coarse;
            if (refine) std::cout << ' ' << (coarse > (2 << pc(full ^ shared)) ?
                                                tail_bound(shared, coarse) : coarse);
            std::cout << '\n';
            win.fill(0);
            pivot.fill(0);
        }
    }
};

int main(int argc, char **argv) {
    assert(argc == 2);
    std::ios::sync_with_stdio(false);
    Search search;
    search.read_graph();
    if (std::string(argv[1]) == "probe") search.probe(true);
    else if (std::string(argv[1]) == "table") search.probe(false);
    else if (std::string(argv[1]) == "check") search.exhaust();
    else return 2;
    return 0;
}

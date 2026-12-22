"""Exact checks for the heavy-pair wheels in BOUND.md. Standard library only."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import chain, combinations
from math import isqrt
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("run with assertions enabled")

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "terminal-census"), str(ROOT / "upper-marginal-sharp" / "terminal")]
import census
from reach_fastrefine import refine, thresholds
from sidon import is_sidon

RESIDUES = (0, 1, 3, 8)
SLOTS = (0, 1, 3, 5, 7, 9)
EDGES = {(0, i) for i in range(1, 6)} | {(1, 5)} | {(i, i + 1) for i in range(1, 5)}
RESIDUE_PAIRS = {r: [(a, b) for a in RESIDUES for b in RESIDUES if (b - a) % 10 == r]
                 for r in range(10)}


def index_pairs(q, prefix, step, last):
    """Ordered x,x+q in [0,prefix) union {prefix,prefix+step,...,last}."""
    q = abs(q)
    low, high = max(q, prefix), min(q + prefix - 1, last)
    bridge = max(0, high // step - (low - 1) // step)
    tail = max(0, (last - prefix - q) // step + 1) if q % step == 0 else 0
    return max(0, prefix - q) + bridge + tail


def helper_multiplicity(d, prefix, step, last):
    return sum(index_pairs((d - b + a) // 10, prefix, step, last)
               for a, b in RESIDUE_PAIRS[d % 10])


def formula_control():
    assert {r for r, pairs in RESIDUE_PAIRS.items() if pairs} == set(range(10)) - {4, 6}
    for step in (1, 2, 3, 7):
        prefix, last = 4 * step, 19 * step
        indices = list(range(prefix)) + list(range(prefix, last + 1, step))
        cloud = sorted(10 * z + a for z in indices for a in RESIDUES)
        diffs = Counter(b - a for a, b in combinations(cloud, 2))
        for d in range(1, cloud[-1] + 12):
            assert helper_multiplicity(d, prefix, step, last) == diffs[d]
    print("Difference formula agrees with all directly enumerated gaps at steps 1, 2, 3, 7.")


def core_site(p, i):
    return 1 + (20 * p + 1) * i + 10 * (i * i % p)


def certify_wheel(row, adj):
    assert all(adj[row[i]] == {row[j] for j in range(6) if tuple(sorted((i, j))) in EDGES}
               for i in range(6))
    assert census.wheel_point(row[1:], row[0], adj) == (Fraction(12, 5), 2)


def rich_label_control():
    """Count the pair-of-pairs in (2), independent of the refinement implementation."""
    sites = list(range(160))
    record = {0, 3, 11}
    assert is_sidon(record)
    # A matching on the live sites: previous graph degree below l=2.
    live = sorted(set(sites) - record)
    graph_edges = set(zip(live[::2], live[1::2]))
    level = 2
    threshold = 8 * level
    classes = defaultdict(list)
    for pair in combinations(sites, 2):
        a, b = pair
        classes["gap", b - a].append(pair)
        classes["sum", a + b].append(pair)

    incidences = Counter()
    rich = charged = 0
    for pairs in classes.values():
        if len(pairs) < threshold:
            continue
        rich += 1
        keep = [pair for pair in pairs if not record.intersection(pair) and pair not in graph_edges]
        if 4 * (len(pairs) - len(keep)) >= threshold:
            charged += 1
            continue
        k = len(keep)
        hits = 0
        for a, b in combinations(keep, 2):
            quad = tuple(sorted(a + b))
            if len(set(quad)) == 4 and all(e not in graph_edges for e in combinations(quad, 2)):
                assert quad[0] + quad[3] == quad[1] + quad[2]
                incidences[quad] += 1
                hits += 1
        assert 6 * hits >= k * k
    assert max(incidences.values()) == 3
    assert 0 < charged < rich
    assert charged * threshold <= 8 * (len(record) * len(sites) + len(graph_edges))
    assert (rich - charged) * threshold**2 <= 32 * len(incidences)
    print(f"Rich-label control: {rich} rich sum or gap classes, {charged} charged, "
          f"{len(incidences)} distinct edge-free four-sets in the other classes.")


def ceil_root(n, exponent):
    value = 1
    while value ** exponent < n:
        value += 1
    return value


def excludes_previous_output(length, level):
    """Check that the local quadruple bounds exclude an entire progression."""
    # If f record sites lie in this progression, f*(f-1)/2 <= length-1.
    f_max = (1 + isqrt(1 + 8 * (length - 1))) // 2
    live_min = length - f_max
    pairs = live_min * (live_min - 1) // 2
    sums = 2 * length - 1
    # Pick exactly live_min of the live sites for Cauchy-Schwarz.
    # 2*sums*Q >= pairs^2-sums*pairs, while 4*Q <= upper4.
    upper4 = length * level**3 + 4 * length * level**2 + 6 * length**2 * level
    return 2 * (pairs * pairs - sums * pairs) > sums * upper4


def chain_row(p):
    assert p > 2 and all(p % d for d in range(2, isqrt(p) + 1))
    m = 8 * p
    level = ceil_root(m, 8)
    ordinary = thresholds(level, "ordinary")[3]
    cutoff = thresholds(level, "final")[3]
    assert 5 < level and 10 < ordinary <= cutoff
    step = isqrt(20 * p // cutoff)
    assert step >= 1
    prefix = step * cutoff
    last = (20 * p // step) * step
    assert prefix <= p and last >= prefix
    helpers = 4 * (prefix + (last - prefix) // step + 1)
    # A second representation includes every actual index on these large rows.
    membership = bytearray(last // 8 + 1)
    for z in chain(range(prefix), range(prefix, last + 1, step)):
        membership[z // 8] |= 1 << (z % 8)
    mask = int.from_bytes(membership, "little")
    assert helpers == 4 * mask.bit_count()
    block_count = (p + 10) // 20
    sample = {i * (block_count - 1) // 7 for i in range(8)}
    high_start = 42 * p * p
    high_end = high_start + 10 * last + max(RESIDUES)
    core_end = core_site(p, p - 1)
    assert high_end <= m * m and 2 * core_end < high_start
    assert core_end + high_end < 2 * high_start

    wheels = 0
    previous = None
    smallest_load = None
    largest_load = 0
    for start in range(0, p - SLOTS[-1], 20):
        row = [core_site(p, start + s) for s in SLOTS]
        if previous is not None:
            assert row[0] - previous > high_end - high_start
        previous = row[-1]
        for i, j in combinations(range(6), 2):
            d = row[j] - row[i]
            assert 0 < d <= 190 * p - 1
            load = helper_multiplicity(d, prefix, step, last)
            if wheels in sample:
                direct = 0
                for a, b in RESIDUE_PAIRS[d % 10]:
                    q = abs((d - b + a) // 10)
                    direct += (mask & (mask >> q)).bit_count()
                assert direct == load
            if (i, j) in EDGES:
                assert load >= cutoff
                smallest_load = min(smallest_load, load) if smallest_load is not None else load
                largest_load = max(largest_load, load)
            else:
                assert load == 0
        wheels += 1
    assert wheels == (p + 10) // 20
    assert helpers + 6 * wheels < 2 * m
    previous_level = ceil_root(m, 4)
    assert excludes_previous_output(prefix, previous_level)
    print(f"p={p} M={m*m} L={level} T4_ordinary={ordinary} T4_final={cutoff} step={step} "
          f"helpers={helpers} target={2*wheels} wheels={wheels} "
          f"edge_load={smallest_load}..{largest_load} nonedge_load=0 bitset_blocks={len(sample)} "
          f"deletion/m>={Fraction(wheels, m)}")
    print(f"  previous L1={previous_level}: full progression of length {prefix} excluded")


def fixture(table, periods):
    # Two small Sidon blocks with the same residues as the prime construction.
    shift = 8000
    rows = [[1, 2, 4, 16, 8, 40], [v + shift for v in (1, 12, 34, 76, 128, 60)]]
    core = {v for row in rows for v in row}
    helpers = {3 * shift + 10 * z + r for z in range(periods) for r in RESIDUES}
    target = {row[i] for row in rows for i in (1, 3)}
    assert is_sidon(core) and is_sidon(target)
    assert 2 * max(core) < min(helpers) and max(core) + max(helpers) < 2 * min(helpers)
    assert min(rows[1]) - max(rows[0]) > max(helpers) - min(helpers)
    _, _, _, cutoff, _ = thresholds(6, table)
    counts = Counter()
    for row in rows:
        adj = {v: set() for v in row}
        for i, j in combinations(range(6), 2):
            a, b = sorted((row[i], row[j]))
            load = sum(h + b - a in helpers for h in helpers)
            assert load == 0 or load >= cutoff
            if load:
                adj[a].add(b)
                adj[b].add(a)
                counts[a, b] = load
        certify_wheel(row, adj)
    return rows, core | helpers, target, counts


def no_answer_replay(host, target, core, level, table):
    """Lex replay for the fixtures. Assert every answer is No, including rules 1 and 5."""
    degree, _, _, cutoff, vertex_cutoff = thresholds(level, table)
    vertices = sorted(host)
    live = set(vertices)
    cap = vertices[-1]
    bit = {v: 1 << v for v in vertices}
    rev = {v: 1 << (cap - v) for v in vertices}
    live_bits, reverse_bits = sum(bit.values()), sum(rev.values())
    adj = {v: set() for v in vertices}
    closed, reverse_closed = bit.copy(), rev.copy()
    by_gap, by_sum = defaultdict(set), defaultdict(set)
    steps = Counter()
    core_queries = {}

    def load(a, b):
        if b in adj[a]:
            return 0
        d, s = abs(b - a), a + b
        free = live_bits & ~(closed[a] | closed[b])
        mirrored = reverse_bits & ~(reverse_closed[a] | reverse_closed[b])
        shifted = mirrored << (s - cap) if s >= cap else mirrored >> (cap - s)
        count = (free & (free >> d)).bit_count() + (free & shifted).bit_count() // 2
        for x, y in chain(by_gap.get(d, ()), by_sum.get(s, ())):
            if free & bit[x] and free & bit[y]:
                count -= 1
        return count

    def remove(v):
        nonlocal live_bits, reverse_bits
        assert v not in target
        live.remove(v)
        live_bits ^= bit[v]
        reverse_bits ^= rev[v]
        for u in adj[v]:
            edge = tuple(sorted((v, u)))
            by_gap[abs(u - v)].remove(edge)
            by_sum[u + v].remove(edge)
            adj[u].remove(v)
            closed[u] ^= bit[v]
            reverse_closed[u] ^= rev[v]
        adj[v].clear()

    # Eligibility only decreases. Rule 1 interrupts a pair query immediately.
    for i, a in enumerate(vertices):
        if a not in live:
            continue
        for j in range(i + 1, len(vertices)):
            b = vertices[j]
            if b not in live:
                continue
            count = load(a, b)
            if count < cutoff:
                continue
            assert a not in target or b not in target
            if a in core or b in core:
                core_queries[a, b] = count
            steps[4] += 1
            by_gap[b - a].add((a, b))
            by_sum[a + b].add((a, b))
            for u, v in ((a, b), (b, a)):
                adj[u].add(v)
                closed[u] |= bit[v]
                reverse_closed[u] |= rev[v]
            if len(adj[a]) >= degree:
                steps[1] += 1
                remove(a)
                break
            if len(adj[b]) >= degree:
                steps[1] += 1
                remove(b)

    for a in vertices:
        if a in live and sum(load(a, b) for b in live if a != b) >= 3 * vertex_cutoff:
            steps[5] += 1
            remove(a)
    return live, adj, core_queries, steps


def full_fixture(table, periods):
    rows, host, target, counts = fixture(table, periods)
    core = {v for row in rows for v in row}
    live, adj, core_queries, steps = no_answer_replay(host, target, core, 6, table)
    assert core_queries == counts
    for row in rows:
        certify_wheel(row, adj)
    if table == "ordinary":
        # Cross-check the bit operations, the lex order and every vertex of the terminal graph.
        ref_live, ref_adj, record, edges, origin, iterations, _ = refine(host, target, 6, table=table)
        assert ref_live == live and ref_adj == adj and not record
        assert iterations == sum(steps.values()) + 1
        assert all(origin[e] == "4no" for e in edges)
    print(f"full fixture table={table} L=6 periods={periods} input={len(host)} "
          f"live={len(live)} rule1={steps[1]} rule4={steps[4]} rule5={steps[5]} "
          f"core_edges={len(counts)} core_load={min(counts.values())}..{max(counts.values())} "
          f"certified_core_wheels={len(rows)} wheel_certificate=12/5>2")


if __name__ == "__main__":
    formula_control()
    rich_label_control()
    full_fixture("ordinary", 50)
    full_fixture("final", 590)
    rows, host, target, _ = fixture("ordinary", 50)
    # Removing residue 8 removes the only way to obtain residue difference 5.
    core = {v for row in rows for v in row}
    reduced = core | {h for h in host - core if h % 10 != 8}
    live, adj, record, _, _, _, _ = refine(reduced, target, 6, table="ordinary")
    assert core <= live and not record
    for row in rows:
        assert {(i, j) for i, j in combinations(range(6), 2) if row[j] in adj[row[i]]} == EDGES - {(0, 3)}
    print("Residue-8 removal: exactly the spoke of difference 5 mod 10 disappears on both wheels.")
    assert is_sidon({core_site(101, i) for i in range(101)})
    for p in (50021, 250007):
        chain_row(p)

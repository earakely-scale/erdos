"""Count equal translation gaps and their active four-sets on the P6(b) hosts."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import comb
from pathlib import Path
from random import Random
import sys

if not __debug__:
    raise RuntimeError("run with assertions enabled")
sys.path.insert(0, str(Path(__file__).resolve().parent))
import density3_check as baseline
from density2 import D, WHEEL_EDGES, next_prime
from density2_ties import Refiner, wheel_cert_ok
from density import census, is_sidon
from reach_fastrefine import thresholds


def shared_columns():
    """Three wheel patterns, all using subsets of the same six offsets."""
    columns = ({0, 1, 2, 3, 4}, {0, 1, 2, 5}, {1, 2, 3, 4, 5})
    shifts = (0, 10_000, 50_000)
    scales = (100, 101, 102)
    level = 6
    table = "ordinary"
    threshold = thresholds(level, table)[3]
    marks, helpers = [], []
    for scale, occupied in zip(scales, columns):
        for a, b in WHEEL_EDGES:
            length = scale * abs(D[a] - D[b])
            marks.append(length)
            helpers.extend([length] * (threshold - len(occupied)))

    lengths = marks + helpers
    prime = next_prime(len(lengths) + 6)
    radix = 2 * (shifts[-1] + scales[-1] * D[-1]) + 1

    def start(i):
        return 1 + radix * (2 * prime * i + i * i % prime)

    pairs = [(start(i), start(i) + length) for i, length in enumerate(lengths)]
    target = {x for pair in pairs[:len(marks)] for x in pair}
    host = {x for pair in pairs for x in pair}
    shape_shifts = {}
    for scale, shift, occupied in zip(scales, shifts, columns):
        pattern = tuple(scale * x for x in D)
        shape_shifts[pattern] = shift
        for j in occupied:
            host.update(start(len(lengths) + j) + shift + x for x in pattern)
    assert len(host) == 2 * len(lengths) + 6 * sum(map(len, columns))
    # A final rule-5 Yes stores three corners of a rectangle in columns 0 and 1.
    # The extra four-sets through its queried site keep that query eligible.
    trigger = start(len(lengths) + 1) - shifts[1]
    assert trigger not in host
    host.add(trigger)
    target.add(trigger)
    rng = Random(530)
    for _ in range(thresholds(level, table)[4]):
        x, y = rng.sample(range(400_000_000_000, 800_000_000_000), 2)
        z = x + y - trigger
        assert len({x, y, z} - host) == 3
        host.update((x, y, z))
    assert 1 <= min(host) and max(host) <= level**16 and is_sidon(target)
    return host, target, shape_shifts, trigger


def origin_counts(pools, shifts):
    """Count unordered pairs of disjoint, equal-gap origin pairs."""
    frequency = Counter()
    overlaps = 0
    columns = []
    for pattern, anchors in pools.items():
        shift = shifts.get(pattern, min(anchors))
        offsets = {a - shift for a in anchors}
        columns.append(offsets)
        for a, b in combinations(sorted(offsets), 2):
            gap = b - a
            frequency[gap] += 1
            overlaps += (b + gap in offsets)
    pairs = sum(frequency.values())
    assert pairs == sum(comb(len(row), 2) for row in columns)
    energy = sum(r*r for r in frequency.values())
    collisions = sum(comb(r, 2) for r in frequency.values()) - overlaps
    assert 0 <= overlaps <= pairs and 2*collisions == energy - pairs - 2*overlaps
    support = len(frequency)
    assert pairs*pairs <= support*energy
    rectangles = sum(comb(len(x & y), 2) for x, y in combinations(columns, 2))
    assert rectangles <= collisions
    return pairs, support, energy, collisions, len(set.union(*columns)), rectangles


def count_quads(quads, wheel_at, label):
    """Independently find both possible matching difference pairings."""
    load = Counter()
    distinct = representations = 0
    for q in quads:
        load.update(q)
        a, b, c, d = q
        if a not in wheel_at or b not in wheel_at or c not in wheel_at or d not in wheel_at:
            continue
        if len({wheel_at[a], wheel_at[b], wheel_at[c], wheel_at[d]}) < 4:
            continue
        assert a < b < c < d and a + d == b + c
        count = int(label[a] == label[b] and label[c] == label[d])
        count += int(label[a] == label[c] and label[b] == label[d])
        representations += count
        distinct += (count > 0)
    return load, distinct, representations


def control_triples(ref, result, trigger):
    """Reconstruct rule 5's triples from the state just before its sole query."""
    assert result["trace"][-1] == (5, trigger)
    assert all(rule == 4 for rule, _ in result["trace"][:-1])
    triples = set()
    for index in ref.by_vert[trigger]:
        triple = frozenset(x for x in ref.quads[index] if x != trigger)
        if triple <= result["U"] and all(b not in result["adj"][a] for a, b in combinations(triple, 2)):
            triples.add(triple)
    return triples


def killed_completions(triples, result):
    """Edge-free final four-sets killed by the stored triples."""
    killed = set()
    for triple in triples:
        a, b, c = sorted(triple)
        for x in (a+b-c, a+c-b, b+c-a):
            if x in result["U"] and x not in triple and not result["adj"][x].intersection(triple):
                killed.add(tuple(sorted((*triple, x))))
    assert killed.isdisjoint(result["live_quads"])
    return killed


def check(name, level, table, host, target, expected_pools, shifts=None, trigger=None):
    _, _, triple_threshold, pair_threshold, vertex_threshold = thresholds(level, table)
    ref = Refiner(host, target, level, table)
    result = ref.run("lex")
    if trigger is None:
        assert all(rule == 4 for rule, _ in result["trace"])
        triples = set()
    else:
        triples = control_triples(ref, result, trigger)
    del ref
    wheels = [tuple(sorted(c)) for c in census.components(result["U"], result["adj"]) if len(c) == 6]
    assert wheel_cert_ok(wheels, result["adj"])
    pools = defaultdict(set)
    wheel_at, label = {}, {}
    for wheel in wheels:
        anchor = wheel[0]
        pattern = tuple(x - anchor for x in wheel)
        pools[pattern].add(anchor)
        for j, x in enumerate(wheel):
            wheel_at[x] = anchor
            label[x] = (pattern, j)
    t = len(wheels)
    k = len(pools)
    assert k == expected_pools and len(wheel_at) == 6*t
    triple_load = Counter(x for triple in triples for x in triple)
    b = max((triple_load[x] for x in wheel_at), default=0)
    assert max(triple_load.values(), default=0) < triple_threshold
    assert max(map(len, pools.values())) <= pair_threshold + 2*b
    pairs, support, energy, collisions, s, rectangles = origin_counts(pools, shifts or {})
    loads, live, live_reps = count_quads(result["live_quads"], wheel_at, label)
    _, killed, killed_reps = count_quads(killed_completions(triples, result), wheel_at, label)
    assert max(loads.values(), default=0) < vertex_threshold
    representations = live_reps + killed_reps
    distinct = live + killed
    assert representations == 36*collisions and representations <= 2*distinct
    assert 36*rectangles <= distinct and 4*live <= sum(loads[x] for x in wheel_at)
    assert killed <= 3*sum(triple <= wheel_at.keys() for triple in triples) <= 6*t*b
    assert 9*(energy - 3*pairs) <= distinct
    # Exact versions of (2) and the common-offset corollary.
    u = Fraction(2*pairs, t)
    density = Fraction(t, k*s)
    assert t >= 2*k and u >= Fraction(t, k) - 1
    for triple_cap in (b, triple_threshold - 1):
        c = Fraction(vertex_threshold - 1, 6) + Fraction(2*triple_cap, 3)
        assert t*u*u <= support*(6*u + 4*c)
        assert t*density*density <= 6*(pair_threshold + 2*triple_cap) + 8*c
    if shifts:
        assert set(shifts) == set(pools)
        assert (k, s, t, rectangles) == (3, 6, 14, 12)
        assert set(result["F"]) == target and len(result["trace"]) == 31
        assert (live, killed) == (430, 2) and b > 0
        assert all(tag[0] == "4yes" for tag in result["origin"].values())
        assert len(result["F"]) == 61
    print(f"{name:15} {level} {table:8} {k} {t} {s} {density} {rectangles} "
          f"{pairs} {support} {collisions} {representations} {live} {killed}", flush=True)


def compare_bounds():
    """Test the two elementary estimates on hypothetical full layouts at L=6."""
    for table in ("ordinary", "final"):
        level = 6
        _, _, B, T, V = thresholds(level, table)
        k = T
        t = k*T
        width = 31*(33*k)
        assert 5*t <= T*width
        assert t*(width + 1) <= level**16  # enough space for disjoint cells
        c = Fraction(V - 1, 6) + Fraction(2*(B - 1), 3)
        cap = 6*(T + 2*(B - 1)) + 8*c
        assert cap < t
        print(f"full layout L=6 {table}: elementary kT={t}, shared-offset cap={cap}")


def main():
    print("host            L table    k t s rho rectangles N D collisions representations live killed")
    assert len(baseline.ROWS) == 11
    for name, level, table, builder, args in baseline.ROWS:
        host, target, _ = builder(level, table, *args)
        expected_pools = args[0] if builder == baseline.host_density else args[-1]
        check(name, level, table, host, target, expected_pools)
    host, target, shifts, trigger = shared_columns()
    check("shared columns", 6, "ordinary", host, target, 3, shifts, trigger)
    compare_bounds()
    print("All eleven DENSITY3 rows and the shared-column control passed.")


if __name__ == "__main__":
    main()

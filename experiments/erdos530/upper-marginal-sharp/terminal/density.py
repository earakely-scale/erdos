"""Replay packings of W5 and S1 from shared pairs in the final refinement."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb, isqrt
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parents[1] / "terminal-census")]
import census
import fastrefine
from reach import FIBRES, check_s1
from reach_fastrefine import refine, thresholds
from sidon import is_sidon


WHEEL_EDGES = [(i, (i + 1) % 5) for i in range(5)] + [(i, 5) for i in range(5)]
FIBRE_INDEX = {v: i for i, fibre in enumerate(FIBRES) for v in fibre}
S1_EDGES = [(a, b) for a, b in combinations(sorted(FIBRE_INDEX), 2)
            if (FIBRE_INDEX[a] - FIBRE_INDEX[b]) % len(FIBRES) in (0, 1, len(FIBRES) - 1)]


def make_host(pools, copies, with_helpers=False, order=6, graph_edges=WHEEL_EDGES):
    """Place all record blocks before all graph blocks in the Sidon order."""
    offsets = tuple(2**i - 1 for i in range(order))
    gap = 2 * offsets[-1] + 1
    block_width = 2 * gap + offsets[-1] if with_helpers else offsets[-1]
    scales = [block_width * (pools - 1) + 1 + j for j in range(pools)]
    radix = 2 * block_width * scales[-1] + 1
    block_count = pools * (len(graph_edges) + copies)
    prime = block_count
    while any(prime % d == 0 for d in range(2, isqrt(prime) + 1)):
        prime += 1
    indices = [2 * prime * i + i * i % prime for i in range(block_count)]
    assert is_sidon(indices)
    starts = iter(1 + radix * i for i in indices)

    marks = []
    helpers = []
    for scale in scales:
        for i, j in graph_edges:
            start = next(starts)
            length = scale * abs(offsets[j] - offsets[i])
            if with_helpers:
                marks.append((start + scale * gap, start + scale * gap + length))
                helpers.append((start, start + 2 * scale * gap + length))
            else:
                marks.append((start, start + length))
    rows = []
    for scale in scales:
        for _ in range(copies):
            start = next(starts)
            rows.append(tuple(start + scale * x for x in offsets))
    host = {v for block in marks + helpers + rows for v in block}
    target = {v for pair in marks for v in pair} | {row[-1] for row in rows}
    assert len(host) == 2 * (len(marks) + len(helpers)) + order * len(rows)
    assert is_sidon(target)
    return host, target, marks, helpers, rows


def count_block_quads(blocks):
    """Count rectangles between blocks, plus four-sets internal to a block."""
    seen = Counter()
    total = 0
    for block in blocks:
        lengths = Counter(b - a for a, b in combinations(sorted(block), 2))
        total += sum(n * seen[d] for d, n in lengths.items())
        total += len(fastrefine.additive_quads(block))
        seen.update(lengths)
    return total


def replay(level, table, pools, with_helpers=False, graph="W5"):
    degree_cutoff, _, _, cutoff, vertex_cutoff = thresholds(level, table)
    order, graph_edges = {"W5": (6, WHEEL_EDGES), "S1": (9, S1_EDGES)}[graph]
    edge_count = len(graph_edges)
    pair_count = comb(order, 2)
    copies = cutoff - 1 if with_helpers else cutoff
    host, target, marks, helpers, rows = make_host(pools, copies, with_helpers, order, graph_edges)
    result = refine(host, target, level, table=table)
    live, adj, record, edges, origin, steps, quad_count = result
    if table == "ordinary":
        assert fastrefine.refine(host, target, level) == result

    assert record == [v for pair in marks for v in pair]
    components = rows + helpers
    assert steps == len(marks) + 1 and live == {v for row in components for v in row}
    assert target & live == {row[-1] for row in rows}
    assert {frozenset(c) for c in census.components(live, adj)} == set(map(frozenset, components))

    # Check the particular recorded pair in (T5) on every edge in the output.
    lengths = {b - a: (a, b) for a, b in marks}
    assert len(lengths) == len(marks)
    sum_witnesses = {frozenset(h): pair for h, pair in zip(helpers, marks)}
    edge_counts = Counter()
    for e in edges:
        a, b = sorted(e)
        if e in sum_witnesses:
            pair = sum_witnesses[e]
            assert a + b == sum(pair)
        else:
            pair = lengths[b - a]
        assert origin[e] == ("4yes", pair)
        edge_counts[pair] += 1
    assert edge_counts == dict.fromkeys(marks, cutoff)

    # Two copies of the same internal length give one additive rectangle.
    record_blocks = [pair + h for pair, h in zip(marks, helpers)] if with_helpers else marks
    assert quad_count == count_block_quads(record_blocks + rows)
    extra = edge_count + 4 * comb(edge_count, 2) if with_helpers else 0
    assert quad_count == pools * (pair_count * comb(copies, 2) + edge_count * copies + extra)
    nonedges = Counter()
    for row in rows:
        expected = {frozenset((row[i], row[j])) for i, j in graph_edges}
        actual = {frozenset((a, b)) for a in row for b in adj[a]}
        assert actual == expected and census.atoms(row, adj) == [set(row)]
        if graph == "W5":
            assert census.wheel_point(row[:5], row[5], adj) == (Fraction(12, 5), 2)
        else:
            assert check_s1(row, adj) == (Fraction(7, 2), 3)
        nonedges.update(b - a for a, b in combinations(row, 2) if b not in adj[a])
    assert len(nonedges) == (pair_count - edge_count) * pools and set(nonedges.values()) == {copies}
    edge_free = sum(comb(n, 2) for n in nonedges.values())
    assert edge_free == (pair_count - edge_count) * pools * comb(copies, 2)
    if table == "ordinary":
        direct = sum(all(b not in adj[a] for a, b in combinations(q, 2))
                     for q in fastrefine.additive_quads(live))
        assert edge_free == direct

    # T0--T2 of terminal/NOTES.md and the residual rule-5 vertex load.
    m = level ** 8
    degrees = Counter(v for e in graph_edges for v in e)
    assert 1 <= min(host) and max(host) <= m * m
    assert len(live) <= len(host) <= 24 * m and len(record) * level <= 12 * len(host)
    assert max(len(adj[v]) for v in live) == max(degrees.values()) < degree_cutoff
    assert edge_free <= 24 * m * level ** 3
    assert (order - 1 - min(degrees.values())) * (copies - 1) < vertex_cutoff
    print(f"graph={graph} L={level} table={table} pools={pools} T={cutoff} "
          f"t={len(rows)} U={len(live)} F={len(record)} r={len(marks)} helpers={2*len(helpers)} "
          f"t/U={Fraction(len(rows), len(live))} F/U={Fraction(len(record), len(live))}")
    print(f"  sites={len(host)} target={len(target)} max_site={max(host)} "
          f"initial_quads={quad_count} edge_free_quads={edge_free} "
          f"4yes={steps - 1} edges={len(edges)} certified_atoms={len(rows)}", flush=True)


def boundary_control():
    """One copy short, all ten record pairs miss the ordinary rule-4 cutoff."""
    level = 6
    cutoff = thresholds(level, "ordinary")[3]
    host, target, _, _, _ = make_host(1, cutoff - 1)
    result = refine(host, target, level)
    assert fastrefine.refine(host, target, level) == result
    live, _, record, edges, _, steps, _ = result
    assert live == host and not record and not edges and steps == 1
    print(f"ordinary boundary control L={level} copies={cutoff-1} T={cutoff}, zero queries")


def reverse_order_control():
    """Count all initially eligible pairs and replay with the block order reversed."""
    level = 6
    cutoff = thresholds(level, "ordinary")[3]
    host, target, marks, helpers, wheels = make_host(2, cutoff - 1, with_helpers=True)
    loads = Counter(p for q in fastrefine.additive_quads(host) for p in combinations(q, 2))
    assert {p: n for p, n in loads.items() if n >= cutoff} == dict.fromkeys(marks, cutoff)
    centre = min(host) + max(host)
    reflected_host = {centre - v for v in host}
    reflected_target = {centre - v for v in target}
    live, adj, record, edges, _, steps, _ = refine(reflected_host, reflected_target, level)
    assert record == [centre - v for p in reversed(marks) for v in reversed(p)]
    assert steps == len(marks) + 1
    assert live == {centre - v for row in wheels + helpers for v in row}
    expected = {frozenset((centre - a, centre - b)) for a, b in helpers}
    for row in wheels:
        expected.update(frozenset((centre - row[i], centre - row[j])) for i, j in WHEEL_EDGES)
        rim = [centre - v for v in row[:5]]
        assert census.wheel_point(rim, centre - row[5], adj) == (Fraction(12, 5), 2)
    assert edges == expected
    print(f"reversed order L=6 pools=2, exactly {len(marks)} initially eligible pairs, "
          f"all {len(wheels)} wheels certified")


if __name__ == "__main__":
    boundary_control()
    for level in (6, 7):
        for table in ("ordinary", "final"):
            replay(level, table, 1)
    replay(6, "ordinary", 2)
    reverse_order_control()
    for level in (6, 7):
        for table in ("ordinary", "final"):
            replay(level, table, 1, with_helpers=True)
    replay(6, "ordinary", 1, with_helpers=True, graph="S1")
    replay(5, "final", 1, with_helpers=True, graph="S1")
    print("All edge origins, atom certificates and packing counts verified.")

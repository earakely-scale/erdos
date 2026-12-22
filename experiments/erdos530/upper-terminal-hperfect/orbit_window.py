"""Exact replay for ORBIT_WINDOW.md, Erdős #530 SIGFOLD windows (t-09a28e5ff7)."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb, isqrt
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("run with assertions enabled")

sys.path.insert(0, str(Path(__file__).resolve().parent))
import sigfold
import census
import density
import ep
import ep2
from density2 import next_prime
from induced import family_b
from reach_fastrefine import additive_quads, refine, thresholds
from sidon import is_sidon


def packing_number(family):
    """Largest pairwise disjoint subfamily, by exhaustive integer bitset search."""
    incident = {}
    for i, member in enumerate(family):
        for v in member:
            incident[v] = incident.get(v, 0) | (1 << i)
    full = (1 << len(family)) - 1
    disjoint = []
    for member in family:
        meets = 0
        for v in member:
            meets |= incident[v]
        disjoint.append(full ^ meets)

    @cache
    def pack(available):
        best = 0
        while available.bit_count() > best:
            first = available & -available
            available ^= first
            i = first.bit_length() - 1
            best = max(best, 1 + pack(available & disjoint[i]))
        return best

    return pack(full)


def record_witnesses(edges, origin):
    result = {}
    for edge in edges:
        tag, pair = origin[edge]
        assert tag == "4yes"
        result[edge] = sigfold.witness_from_pair(*edge, pair)
    return result


def short_multiplicity(sites, edge_wit, g, b):
    """Peak nonedge multiplicity at a positive gap j*g with j < b."""
    counts = Counter()
    for u, v in combinations(sorted(sites), 2):
        d = v - u
        if d < b * g and d % g == 0 and frozenset((u, v)) not in edge_wit:
            counts[d] += 1
    return max(counts.values(), default=0)


def report(name, live, edge_wit, atoms, nu, delta, cutoff=None):
    cover, rows = sigfold.sig_fold_cover(sorted(live), atoms, edge_wit)
    signatures = {tuple(row[0]) for row in rows}
    max_w = max(row[6] for row in rows)
    geom_caps, pair_caps = [], []
    for sig, g, bandwidth, key, _, _, w, _ in rows:
        assert bandwidth % g == 0
        b = bandwidth // g
        reflected, centre2, _, _ = sigfold.sig_params(sig)
        pieces = 1
        if reflected:
            pieces = 2 if (centre2 - key) % g == key else 4
        # Every terminal replay here has no stored triples. For EP use the
        # measured multiplicity, which imposes no terminal assumption.
        measured = short_multiplicity(live, edge_wit, g, b)
        mu = measured
        if cutoff is not None:
            mu = 2 * (cutoff + 2 * delta)
            assert measured <= mu
        a = pieces * (delta + 1)
        pair_cap = (a + isqrt(a * a + 8 * pieces * mu * (b - 1))) // 2
        assert w <= min(len(live), pieces * b, pair_cap)
        geom_caps.append(pieces * b)
        pair_caps.append(pair_cap)
    n = len(signatures)
    upper = max(min(len(live), geom, pairs) for geom, pairs in zip(geom_caps, pair_caps))
    print(f"{name}: U={len(live)} family={len(atoms)} N={n} w*={max_w} nu={nu} "
          f"N*w*nu={n * max_w * nu} geom<={max(geom_caps)} pair<={max(pair_caps)} "
          f"combined<={upper}", flush=True)
    return cover, rows


def block_replay(level, pools, kind, helpers):
    cutoff = thresholds(level, "ordinary")[3]
    order, edges = (6, density.WHEEL_EDGES) if kind == "W5" else (9, density.S1_EDGES)
    copies = cutoff - int(helpers)
    host, target, marks, small, blocks = density.make_host(pools, copies, helpers, order, edges)
    live, adj, record, actual, origin, steps, _ = refine(host, target, level)
    assert set(record) == {v for pair in marks for v in pair}
    assert steps == len(marks) + 1
    assert live == host - set(record) and len(host) <= 24 * level**8
    assert max(host) <= level**16 and len(record) * level <= 12 * len(host)
    assert set(actual) == ({frozenset((row[i], row[j])) for row in blocks for i, j in edges}
                           | {frozenset(pair) for pair in small})
    witnesses = record_witnesses(actual, origin)
    atoms = []
    for row in blocks:
        if kind == "W5":
            assert sigfold.is_w5(row, adj)
            atoms.append(tuple(row))
        else:
            # S1 has two doubled fibres. Keeping all seven fibres and just
            # one doubled gives its four copies of the minimal type M15.
            for fibre in density.FIBRES:
                if len(fibre) == 2:
                    for i in fibre:
                        atoms.append(tuple(row[:i] + row[i + 1:]))
    nu = len(blocks)     # all members in one block intersect, and blocks are disjoint
    name = f"{kind} L={level} pools={pools} helpers={int(helpers)}"
    report(name, live, witnesses, atoms, nu, max(len(adj[v]) for v in live), cutoff)


def interval_row(index, cap):
    _, sums, diffs = family_b(index)
    sites = list(range(1, max(sums) + 3))
    adj, family, _, _ = ep.atoms_of(sites, sums, diffs, cap)
    witnesses = {frozenset((sites[i], sites[j])): sigfold.witness_from_host(sites[i], sites[j], sums, diffs)
                 for i, j in combinations(range(len(sites)), 2) if adj[i] >> j & 1}
    atoms = [tuple(sites[v] for v in member) for member in family]
    report(f"EP [1,{sites[-1]}] cap={cap}", sites, witnesses, atoms, packing_number(family),
           max(a.bit_count() for a in adj))


def mobius_row(k):
    _, _, _, place, paths, sites, sums, diffs, _ = ep2.embed_mobius(k, k, 9, 5, 5, 30, 5)
    witnesses = {frozenset((u, v)): sigfold.witness_from_host(u, v, sums, diffs)
                 for path in paths.values() for u, v in zip(path, path[1:])}
    family = ep2.family(k, k)
    assert packing_number([vertices for vertices, _ in family]) == 1
    # Intersecting base sets lift to intersecting sets, and the family is nonempty.
    atoms = set()
    for vertices, edges in family:
        member = {place[v] for v in vertices}
        for edge in edges:
            member.update(paths[tuple(sorted(edge))])
        atoms.add(tuple(sorted(member)))
    assert len(atoms) == len(family)
    degree = Counter(v for edge in witnesses for v in edge)
    report(f"EP2 M({k},{k}) family", sites, witnesses, sorted(atoms), 1, max(degree.values()))


def et_site(p, i):
    return 2 * p * i + i * i % p


def check_residual(live, edges, cutoff, pad_rows):
    """Endpoint and gap certificates used for (T2), (T2'), (T3), (T4)."""
    quads = additive_quads(live)
    assert len(quads) == 9 * comb(cutoff, 2) + comb(cutoff + pad_rows, 2)
    for q in quads:
        assert any(frozenset(pair) in edges and frozenset(q).difference(pair) in edges
                   for pair in combinations(q, 2))
    nonedges = Counter()
    for a, b in combinations(sorted(live), 2):
        assert (a + b) % 2 or (a + b) // 2 not in live
        if frozenset((a, b)) not in edges:
            nonedges[b - a] += 1
    assert max(nonedges.values()) <= 2


def padded_replay(level):
    """Replay one wheel with a matching on Sidon row positions in the middle band."""
    m = level**8
    band = m * m // 4
    cutoff = thresholds(level, "ordinary")[3]
    offsets = (0, 1, 3, 7, 15, 31)
    pairs = sorted(tuple(sorted(edge)) for edge in density.WHEEL_EDGES)
    q = next_prime(10 * cutoff + 1)
    starts = [1 + 63 * et_site(q, i) for i in range(10 * cutoff + 1)]
    width = starts[-1] + 31

    def row(start, pair):
        i, j = pair
        return (start, start + offsets[j] - offsets[i] + (3 * band if j == 5 else 0))

    marked = [row(start, pair) for start, pair in zip(starts[:10], pairs)]
    core = tuple(starts[10] + off + (3 * band if i == 5 else 0) for i, off in enumerate(offsets))
    spare_starts = iter(starts[11:])
    helpers = [row(next(spare_starts), pair) for pair in pairs for _ in range(cutoff - 1)]
    assert next(spare_starts, None) is None
    p = next_prime((m + 31) // 32)
    stride = 1 + width // p
    lower = {band + 3 * et_site(p, i) for i in range(0, p, stride)}
    padding = lower | {x + 1 for x in lower}
    assert 2 * max(width, 6 * p * p + 1) < band and p * stride > width
    marks = {v for pair in marked for v in pair}
    target = lower | marks
    host = padding | marks | set(core) | {v for pair in helpers for v in pair}
    assert is_sidon(target) and 1 <= min(host) and max(host) <= m * m
    live, adj, record, edges, origin, steps, nq = refine(host, target, level)
    assert nq == 9 * comb(cutoff + 1, 2) + comb(cutoff + 1 + len(lower), 2) and steps == 11
    assert record == [v for pair in marked for v in pair] and live == host - marks
    assert len(live) <= len(host) <= 24 * m and len(record) * level <= 12 * len(host)
    assert edges == ({frozenset((core[i], core[j])) for i, j in pairs}
                     | {frozenset(pair) for pair in helpers}
                     | {frozenset((x, x + 1)) for x in lower})
    assert min(len(adj[v]) for v in live) == 1 and max(len(adj[v]) for v in live) == 5 < level
    assert census.wheel_point(core[:5], core[5], adj) == (Fraction(12, 5), 2)
    witnesses = record_witnesses(edges, origin)
    assert all(w == ("T", max(e) - min(e)) for e, w in witnesses.items())
    check_residual(live, edges, cutoff, len(lower))
    cover, rows = report(f"padded W5 L={level}", live, witnesses, [core], 1, 5, cutoff)
    assert len(rows) == 1 and rows[0][1:3] == (1, 3 * band + 31)
    assert padding <= cover and len(padding) <= rows[0][6]
    print(f"  T={cutoff} p={p} stride={stride} padding={len(padding)} "
          f"initial_four_sets={nq} actual_greedy_window={len(cover)} tau=1", flush=True)


def main():
    print("[exact computation] Ordinary last-refinement replays; EP rows are host families.")
    block_replay(8, 1, "W5", False)
    block_replay(7, 2, "W5", True)
    block_replay(7, 1, "S1", True)
    interval_row(3, 10)
    interval_row(4, 10)
    mobius_row(9)
    padded_replay(6)


if __name__ == "__main__":
    main()

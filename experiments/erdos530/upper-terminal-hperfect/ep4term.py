"""Final-table terminal graphs on EP4's square hosts. Run with python3 -B."""
from collections import Counter

if not __debug__:
    raise RuntimeError("run with assertions enabled")

import ep4
import mobterm
import mobterm_lk as padding


def check_full_refiner(C, I, shift, L, rec, expected):
    """Compare the unmodified refiner's ordered trace and each edge's origin."""
    U, _, F, E, origins, steps, _ = mobterm.refine(
        [v + shift for v in C], [v + shift for v in I], L, table="final")
    assert steps == 5
    assert F == [v + shift for pair in sorted(rec.values()) for v in pair]
    assert set(U) == {v + shift for v in set(C) - set(I)}
    assert E == set(origins)
    assert {frozenset(v - shift for v in edge) for edge in E} == set(expected)
    for edge, (tag, query) in origins.items():
        key = expected[frozenset(v - shift for v in edge)]
        assert tag == "4yes" and tuple(v - shift for v in query) == rec[key]


def run(k):
    _, _, _, place, paths, sums_used, lengths, _, (_, _, D, _) = ep4.build(k)
    X, degree = ep4.fast_check(paths, place, sums_used, lengths)
    assert sums_used == {0, 5} and lengths == {1, 13 * k} and D == 13 * k
    assert len(X) == (55 * k * k - 18 * k - 3) // 2 and degree == 4
    assert all(4 * D < abs(x) < 7 * k * D for x in X)
    assert set(X).isdisjoint({-7, 12, -324, D - 324})
    if k in (3, 5):
        small_bridges = sorted(-x for x in X if -324 <= x < 0)
        assert small_bridges == {3: [180, 247, 319], 5: [301]}[k]

    sums, diffs = padding.site_counts(X)
    L, B, indices, load = padding.choose_level(X, D, sums, diffs)
    assert L == {3: 7, 5: 7, 7: 9, 9: 12}[k]
    padding.check_band(indices)
    C, I, rec, pads, cls, shift, dummy = padding.separated_host(X, D, L, B, indices)
    expected = {frozenset(pair): key for key in rec for pair in cls[key] + pads[key]}
    core_edges = {frozenset((v, w)) for path in paths.values() for v, w in zip(path, path[1:])}
    assert {frozenset(edge) for group in cls.values() for edge in group} == core_edges
    degrees = Counter(v for edge in expected for v in edge)
    assert len(expected) == len(core_edges) + len(indices)
    assert all(degrees[v] == 1 for group in pads.values() for edge in group for v in edge)
    T1, _, _, T4, T5 = mobterm.thresholds(L, "final")
    assert max(degrees.values()) == 4 < T1 and degrees[dummy] == 0
    for edge, key in expected.items():
        assert mobterm.relation(*edge, 5, D) == mobterm.relation(*rec[key], 5, D) == [key]

    U = sorted(set(C) - set(I))
    vertex_bound = (len(X) - 1) * load // 3
    assert load < T4 and vertex_bound < T5
    print(f"k={k} D={D} L={L} core={len(X)} pads={len(indices)} "
          f"|U|={len(U)} core edges={len(core_edges)}", flush=True)
    padding.check_pad_quads(U, sums, cls, pads)
    padding.check_queries(C, I, rec, expected, T4)
    padding.check_terminal_estimates(L, len(U), max(sums.values()), max(diffs.values()))
    print(f"  rule 4 Yes (length {D}, length 1, sum 5, sum 0); "
          f"terminal loads <= {load} < {T4}, <= {vertex_bound} < {T5}; T0-T5 pass", flush=True)
    if k <= 5:
        check_full_refiner(C, I, shift, L, rec, expected)
        print("  accepted refiner: four Yes queries in order, then termination; "
              "all vertices and edge origins match", flush=True)


if __name__ == "__main__":
    for width in (3, 5, 7, 9):
        run(width)

"""Cross-check the star-order enumerator against the independent full-subset DFS."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from linegraph import enum_star as star
from search.graphs import automorphisms, to_graph6


def reference(graph, directory):
    g6 = to_graph6(graph.adj)
    name = f"g6:{g6}:" + ",".join(["1"] * graph.m) + ":2"
    out = directory / "rules.json"
    command = [sys.executable, "-IBu", str(HERE.parent / "antihole" / "enum_fast.py"),
               name, str(out), "--split", "0", "--samples", "2048", "--jobs", str(directory / "jobs")]
    run = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if run.returncode:
        raise RuntimeError(f"enum_fast.py exited {run.returncode}\n{run.stdout}")
    counts = re.search(r"^generic max-a rules (\d+) up to weight-preserving symmetry of "
                       + re.escape(name) + r" (\d+) time ", run.stdout, re.MULTILINE)
    assert counts, run.stdout
    tables = json.loads(out.read_text())
    canonical = {tuple(f) for f in tables}
    assert len(canonical) == len(tables) == int(counts[2])
    return int(counts[1]), canonical


def validate_rules(name):
    graph = star.StarEnumerator(name)
    induced = {tuple(p[1 << i].bit_length() - 1 for i in range(graph.m)) for p in graph.maps}
    assert induced == set(automorphisms(graph.adj))
    with TemporaryDirectory() as directory:
        ref_count, ref_tables = reference(graph, Path(directory))
    labelled, least_tables, emitted = set(), set(), set()
    stats = Counter()
    for i, orbit in enumerate(graph.orbits):
        for rule in graph.rules(i, stats):
            assert graph.layers_of(rule.table) == orbit.layers
            assert graph.representative(rule.table) == rule.table
            images = {star.relabel_table(rule.table, p) for p in graph.maps}
            assert images.isdisjoint(labelled) and len(images) == rule.orbit_size
            labelled.update(images)
            least_tables.add(min(images))
            emitted.add(rule.table)
    assert len(labelled) == ref_count and least_tables == ref_tables
    assert emitted == {graph.representative(f) for f in ref_tables}
    if name == "H5:m5#1":
        assert (ref_count, len(ref_tables)) == (120, 12)
        # Edges 1,0,2 in this labelling form a path, in that order. The same
        # star orders admit either winner on it, on opposite sides of a0=a1+a2.
        tables = [star.lg_check.rule(graph.edges, graph.closed, star.generic(a), False)
                  for a in [(5, 3, 4, 2, 1), (9, 3, 4, 2, 1)]]
        assert [f[7] for f in tables] == [6, 1]
        assert graph.layers_of(tables[0]) == graph.layers_of(tables[1])
        assert all(tuple(f) in labelled for f in tables)
        print("C5 path (1,0,2) has winners {1,2} and {0} with the same star orders")
    digest = sha256(json.dumps(sorted(least_tables), separators=(",", ":")).encode()).hexdigest()
    assert stats["classes"] == len(least_tables)
    prunes = stats["farkas"] + stats["reused"]
    print(f"{name} L(H)={to_graph6(graph.adj)} labelled={len(labelled)} classes={len(least_tables)} "
          f"certified_prunes={prunes} full_table_entries={1 << graph.m} "
          f"enum_fast_table_set=equal sha256={digest}")


def labelled_star_count(graph):
    # Inclusion-exclusion over nonempty subsets of the sources. These subsets are matchings.
    counts = [1]
    for x in range(1, graph.full + 1):
        counts.append(sum((-1)**(s.bit_count() - 1) * counts[x ^ s]
                          for s in graph.options[x] if s))
    return counts[-1]


def dense_orbits(name, expected):
    graph = star.StarEnumerator(name)
    labelled = sum(len(graph.maps) // len(o.stabilizer) for o in graph.orbits)
    assert len(graph.orbits) == expected and labelled_star_count(graph) == labelled
    layers = [o.layers for o in graph.orbits]
    assert layers == sorted(set(layers))
    sizes = []
    for orbit in graph.orbits:
        base, fixed, choices, witness = graph._comparisons(orbit.layers)
        assert all(star.dot(r, witness) > 0 for r in base)
        assert len(fixed) + len(choices) == len(graph.contests)
        sizes.append(len(choices))
    print(f"{name} Aut={len(graph.maps)} labelled_star_orders={labelled} star_orbits={len(graph.orbits)} "
          f"source_inclusion_exclusion=equal unresolved_comparisons={min(sizes)}..{max(sizes)}")
    i = len(graph.orbits) // 2
    tables = set()
    for rule in graph.rules(i):
        assert rule.table == graph.representative(rule.table) and rule.table not in tables
        tables.add(rule.table)
    assert tables
    print(f"  orbit={i} classes_with_checked_full_tables={len(tables)}")


def main():
    catalogue = {name: tuple(edges) for name, n, edges in star.lg_check.tested_graphs() if n == 5}
    assert catalogue == star.named_graphs()
    # The two rows sum to (0,0,-1). Positivity is essential to this certificate.
    a, b = (1, -1, -1), (-1, 1, 0)
    witness, terms = star.decide((a, b))
    assert witness is None
    star.check_certificate(terms, (a, b))
    assert any(sum(k * r[i] for r, k in terms) < 0 for i in range(3))
    try:
        star.check_certificate(((a, 1),), (a, b))
    except AssertionError:
        pass
    else:
        raise AssertionError("accepted a corrupted Farkas certificate")
    print("Positive-weight Farkas control passed. The corrupted certificate was rejected.")
    validate_rules("H5:m5#1")
    validate_rules("H5:m6#1")
    for name, expected in [("H5:m8#2", 996), ("H5:m8#1", 2382), ("H5:m9#1", 5520)]:
        dense_orbits(name, expected)


if __name__ == "__main__":
    main()

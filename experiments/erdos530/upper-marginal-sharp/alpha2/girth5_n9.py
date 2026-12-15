#!/usr/bin/env python3
"""Midpoint certificates for sampled edge-first rules on graphs of odd girth five.

The pilot measures five nine-vertex graphs. The sample covers the full census.
The n8 control replays the reference grid and all seven maximal insufficient
grids. The structure command replays the sampled rules on their five-cycle faces.
"""
import argparse
from collections import Counter
from fractions import Fraction
from functools import cache
from hashlib import sha256
from itertools import combinations, islice
import json
from multiprocessing import Pool
from pathlib import Path
import random
import re
from struct import pack
import sys
from time import monotonic, process_time

if not __debug__:
    raise SystemExit("run without -O so that the certificate checks execute")

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import girth5 as cert
from graphs import from_graph6


FAMILIES = ("max_a", "edge_first")
# (graph, zero-based generic rule) -> (omitted axis, surviving slack).
# These are the seven witnesses in the accepted girth5_grids.log.
N8_CONTROLS = {(407, 70): (1, "-1/512"), (97, 50): (2, "-1/512"),
               (97, 78): (3, "-1/512"), (201, 76): (4, "-1/512"),
               (85, 48): (5, "-1/512"), (131, 0): (6, "-1/1024"),
               (103, 16): (7, "-1/1024")}


def census(n):
    graphs = cert.alpha.tf_graphs(n)
    girths = Counter()
    selected = {}
    for i, adj in enumerate(graphs):
        if cert.alpha.bipartite(adj):
            continue
        g = cert.alpha.odd_girth(adj)
        girths[g] += 1
        if g == 5:
            selected[i] = adj
    expected = {5: 756, 7: 21, 9: 1} if n == 9 else {5: 104, 7: 3}
    assert girths == expected and len(graphs) == (1897 if n == 9 else 410)
    print(f"n={n} triangle_free={len(graphs)} nonbipartite={sum(girths.values())} "
          f"odd_girth={dict(sorted(girths.items()))} selected={len(selected)}", flush=True)
    return len(graphs), selected


def five_cycles(adj):
    """A five-cycle in a triangle-free graph is induced and is determined by its vertices."""
    for vertices in combinations(range(len(adj)), 5):
        mask = sum(1 << v for v in vertices)
        if all((adj[v] & mask).bit_count() == 2 for v in vertices):
            yield mask


def features(adj):
    cycles = list(five_cycles(adj))
    assert cycles
    shared = cycles[0]
    for mask in cycles[1:]:
        shared &= mask
    return len(cert.alpha.edges(adj)), len(cycles), shared.bit_count()


@cache
def patterns(n):
    return cert.split_patterns(n)


def check_grid(adj, f, witness, values, bound, omitted=0):
    """Test the requested grid first. On failure record a certifying refinement or a violation."""
    n = len(adj)
    fixed = [v for v in range(n) if v != omitted]
    attempts = []
    for axes in (fixed, range(n), None):
        stats = cert.Statistics()
        try:
            valid = cert.check_rule(adj, f, witness, values, bound, stats, axes=axes)
        except cert.InsufficientGrid as err:
            # The rule/graph are recorded once in the row. The path, index and
            # rational coefficient identify a face of the failed subdivision.
            attempts.append(str(err.__cause__ or err).removeprefix("path="))
            continue
        if not valid:
            return None, None
        repair = None
        if attempts:
            extra = sorted((v, str(t)) for v, t in stats.locations
                           if v == omitted or t != Fraction(1, 2))
            assert extra
            repair = {"failed": attempts, "extra_midplanes": extra, "witness": witness}
        return stats, repair
    raise AssertionError("unrestricted bisection cannot exhaust a fixed grid")


def rule_tables(adj, graph_count, graph, rules, seed, mode, digest):
    rng = random.Random((seed * graph_count + graph) * 2 + mode)
    for f, witness in cert.sample_rules(adj, rules, rng, mode):
        digest.update(pack(f"<{len(f)}H", *f))
        yield f, witness


def check_graph(job):
    graph, adj, graph_count, rules, seed, bound, regression = job
    n = len(adj)
    start = process_time()
    edges, cycles, common = features(adj)
    row = {"graph": graph, "H": cert.to_graph6(adj), "edges": edges, "cycles": cycles,
           "common_vertices": common}
    digest = sha256()
    for mode, family in enumerate(FAMILIES):
        total = cert.Statistics()
        repairs = []
        tables = rule_tables(adj, graph_count, graph, rules, seed, mode, digest)
        for j, (f, witness) in enumerate(tables):
            values = cert.root_values(patterns(n), f)
            if j == 0:
                cert.check_root(adj, f, values)
            stats, repair = check_grid(adj, f, witness, values, bound)
            if stats is None:
                print(f"violation graph={graph} family={family} rule={j}", flush=True)
                return None
            if repair is not None:
                repairs.append({"rule": j, **repair})
            if regression and mode == 0 and (graph, j) in N8_CONTROLS:
                axis, slack = N8_CONTROLS[graph, j]
                _, fix = check_grid(adj, f, witness, values, bound, omitted=axis)
                assert fix and len(fix["failed"]) == 1 and fix["failed"][0].endswith("slack=" + slack)
                assert fix["extra_midplanes"] == [(axis, "1/2")]
                row.setdefault("omission_controls", []).append(axis)
            total.merge(stats)
        count, need, cuts, depth = total.counts()
        assert count == rules
        row[family] = {"rules": count, "split": need, "cuts": cuts, "depth": depth,
                       "max_root": str(Fraction(total.peak, 1 << n)), "grid_fail": len(repairs)}
        if repairs:
            row[family]["repairs"] = repairs
    row["sha256"] = digest.hexdigest()
    row["cpu_s"] = round(process_time() - start, 4)
    return row


def run(args):
    start = monotonic()
    n = 8 if args.mode == "n8" else 9
    graph_count, graphs = census(n)
    rules = args.rules
    if args.mode == "n8":
        selected = sorted({graph for graph, _ in N8_CONTROLS})
    elif args.mode == "pilot":
        by_density = sorted(graphs, key=lambda i: (*features(graphs[i])[:2], i))
        selected = [by_density[k * (len(by_density) - 1) // 4] for k in range(5)]
    else:
        selected = sorted(graphs)
    if args.graphs:
        if not set(args.graphs) <= set(selected):
            raise ValueError("a requested graph ID is outside the selected population")
        selected = sorted(set(args.graphs))
    axes = list(range(1, n))
    print(f"mode={args.mode} graphs={len(selected)} seed={args.seed} rules_per_family={rules} "
          f"bound={args.bound} midpoint_axes={axes} boxes={2**len(axes)} jobs={args.jobs}", flush=True)
    jobs = [(i, graphs[i], graph_count, rules, args.seed, args.bound, args.mode == "n8")
            for i in selected]
    pool = Pool(args.jobs) if args.jobs > 1 else None
    rows = []
    try:
        results = pool.imap(check_graph, jobs) if pool else map(check_graph, jobs)
        for row in results:
            if row is None:
                print("VIOLATION VERIFIED", flush=True)
                return 1
            print(json.dumps(row, separators=(",", ":")), flush=True)
            rows.append(row)
    finally:
        if pool:
            pool.terminate()
            pool.join()
    for family in FAMILIES:
        totals = {key: sum(row[family][key] for row in rows)
                  for key in ("rules", "split", "cuts", "grid_fail")}
        print(f"{family} {totals} max_depth={max(row[family]['depth'] for row in rows)}")
    if args.mode == "n8" and not args.graphs:
        assert sorted(v for row in rows for v in row.get("omission_controls", [])) == list(range(1, 8))
        assert all(row[family]["grid_fail"] == 0 for row in rows for family in FAMILIES)
    print(f"graphs_verified={len(rows)} graph_cpu_s={sum(row['cpu_s'] for row in rows):.3f} "
          f"wall_s={monotonic()-start:.3f}")
    print("ALL VERIFIED")
    return 0


def cycle_face_counts(row, seed):
    """Flag rules with a root coefficient above 2 on an all-single five-cycle face."""
    adj = from_graph6(row["H"])
    assert len(adj) == 9 and cert.alpha.odd_girth(adj) == 5
    assert features(adj) == (row["edges"], row["cycles"], row["common_vertices"])
    row["degree_0"] = adj[0].bit_count()
    faces = []
    for cycle in five_cycles(adj):
        # Pick one orientation of each of the 16 unordered complementary splits.
        pairs = [(x, x ^ cycle) for x in range(1 << 9) if x & cycle == x and x < (x ^ cycle)]
        assert len(pairs) == 16
        faces.append((cycle, pairs))
    digest = sha256()
    for mode, family in enumerate(FAMILIES):
        count = 0
        tables = rule_tables(adj, 1897, row["graph"], row[family]["rules"], seed, mode, digest)
        for f, _ in tables:
            pv = cert.alpha.pivots(9, f)
            if any(sum((pv[x] & pv[y] & cycle).bit_count() for x, y in pairs) > 2 * len(pairs)
                   for cycle, pairs in faces):
                count += 1
        assert count <= row[family]["split"]
        row[family]["face"] = count
    assert digest.hexdigest() == row["sha256"], f"rule tables differ on graph {row['graph']}"


def midpoint_witnesses(rows, seed):
    """One in-sample obstruction for each of the nine maximal proper midpoint grids."""
    by_id = {row["graph"]: row for row in rows}
    # (canonical graph ID, zero-based generic rule) indexed by the omitted axis.
    witnesses = [(1890, 14), (1890, 14), (1887, 24), (1516, 49), (1887, 37),
                 (1866, 49), (1890, 15), (1887, 25), (1740, 9)]
    for axis, (graph, rule) in enumerate(witnesses):
        row = by_id[graph]
        adj = from_graph6(row["H"])
        # structure has already verified the complete rule-table digest on this graph.
        tables = rule_tables(adj, 1897, graph, row["max_a"]["rules"], seed, 0, sha256())
        f, witness = next(islice(tables, rule, rule + 1))
        values = cert.root_values(patterns(9), f)
        _, fix = check_grid(adj, f, witness, values, Fraction(2), omitted=axis)
        assert fix and len(fix["failed"]) == 1 and fix["extra_midplanes"] == [(axis, "1/2")]
        print(f"omitted={axis} graph={graph} max_a_rule={rule} path={fix['failed'][0]} "
              f"repaired=axis_{axis}_at_1/2")


def structure(log):
    lines = log.read_text().splitlines()
    if len(lines) < 3 or lines[-1] != "ALL VERIFIED" or not lines[1].startswith("mode=sample "):
        raise ValueError("expected a completed nine-vertex sample log")
    header = re.search(r"seed=(-?\d+) rules_per_family=(\d+) bound=2 ", lines[1])
    if not header:
        raise ValueError("expected a sample with bound 2")
    seed, rules = map(int, header.groups())
    rows = [json.loads(line) for line in lines if line.startswith("{")]
    assert len(rows) == len({r["graph"] for r in rows}) == len({r["H"] for r in rows}) == 756
    for row in rows:
        assert all(row[family]["rules"] == rules for family in FAMILIES)
        cycle_face_counts(row, seed)
    print("All 756 rule-table SHA-256 digests reproduced.")
    print("stratum graphs rules_per_family | max_a: split face cuts depth grid_fail "
          "| edge_first: split face cuts depth grid_fail")

    def report(name, group):
        groups = []
        for family in FAMILIES:
            stats = [r[family] for r in group]
            values = [sum(s[key] for s in stats) for key in ("split", "face", "cuts")]
            values += [max(s["depth"] for s in stats), sum(s["grid_fail"] for s in stats)]
            groups.append(" ".join(map(str, values)))
        print(f"{name} {len(group)} {len(group)*rules} | " + " | ".join(groups))

    report("all", rows)
    for key, bins in (("cycles", [(1, 1), (2, 3), (4, 7), (8, 126)]),
                      ("edges", [(5, 8), (9, 10), (11, 12), (13, 14), (15, 17)]),
                      ("degree_0", [(k, k) for k in range(4)])):
        assert all(sum(lo <= row[key] <= hi for lo, hi in bins) == 1 for row in rows)
        for lo, hi in bins:
            group = [r for r in rows if lo <= r[key] <= hi]
            if group:
                report(f"{key}={lo}..{max(r[key] for r in group)}", group)
    report("common_vertex=yes", [r for r in rows if r["common_vertices"]])
    report("common_vertex=no", [r for r in rows if not r["common_vertices"]])
    for family in FAMILIES:
        mixed = sum(0 < row[family]["split"] < rules for row in rows)
        print(f"{family} graphs_with_both_split_and_unsplit_rules={mixed}")
    if seed == 530 and rules >= 50:
        midpoint_witnesses(rows, seed)
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="mode", required=True)
    analysis = commands.add_parser("structure")
    analysis.add_argument("log", type=Path, nargs="?", default=HERE / "logs/girth5_n9_sample.log")
    for mode, rules in (("pilot", 20), ("sample", 50), ("n8", 100)):
        sub = commands.add_parser(mode)
        sub.add_argument("--rules", type=int, default=rules, help="distinct rules per graph and family")
        sub.add_argument("--seed", type=int, default=530)
        sub.add_argument("--jobs", type=int, default=1)
        sub.add_argument("--bound", type=Fraction, default=Fraction(2))
        sub.add_argument("--graphs", type=int, nargs="+", help="replay selected canonical graph IDs")
    args = parser.parse_args()
    if args.mode == "structure":
        return structure(args.log)
    if min(args.jobs, args.rules) < 1:
        parser.error("jobs and rules must be positive")
    if args.mode == "n8" and (args.seed != 530 or args.rules != 100 or args.bound != 2):
        parser.error("n8 replays the published seed 530 with 100 rules per family and bound 2")
    return run(args)


if __name__ == "__main__":
    sys.exit(main())

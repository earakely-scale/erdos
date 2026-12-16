#!/usr/bin/env python3
"""Exact midpoint tests for sampled rules on ten-vertex graphs of odd girth five."""
import argparse
from collections import Counter, defaultdict
import ctypes
from fractions import Fraction
from functools import cache
from hashlib import sha256
import json
from multiprocessing import Pool
from pathlib import Path
import random
import sqlite3
import sys
from tempfile import NamedTemporaryFile
from time import monotonic, process_time

if not __debug__:
    raise SystemExit("run without -O so the certificate checks execute")

sys.path.insert(0, str(Path(__file__).resolve().parent))
import girth5 as cert
import girth5_n9 as previous
from graphs import from_graph6


N = 10
AXES = set(range(N))
FULL = (1 << N) - 1
CENSUS_SHA256 = "9517a32c508503ebf152523e0e6f54d65774db25d1784e711ed58af84674673a"
# Independent first-available-edge evaluation of every table in the published main design.
MAIN_TABLES_SHA256 = "9d14bdffa7614c2e75a5a6dca2aa03f6c02dcfb425ec18cce28a559f0c1e6862"


def census(cache_path):
    """Generate the canonical census once. A saved graph6 file preserves its indices."""
    if cache_path and cache_path.exists():
        data = cache_path.read_bytes()
        graphs = [from_graph6(s) for s in data.decode("ascii").splitlines()]
    else:
        graphs = cert.alpha.tf_graphs(N)
        data = "".join(cert.to_graph6(h) + "\n" for h in graphs).encode("ascii")
    digest = sha256(data).hexdigest()
    if digest != CENSUS_SHA256:
        raise ValueError(f"unexpected hash for the ten-vertex canonical census: {digest}")
    assert len(graphs) == 12172 and graphs == sorted(set(graphs))
    assert all(len(h) == N and cert.alpha.is_triangle_free(h) for h in graphs)
    by_edges = defaultdict(list)
    girths = Counter()
    for graph, adj in enumerate(graphs):
        if cert.alpha.bipartite(adj):
            continue
        g = cert.alpha.odd_girth(adj)
        girths[g] += 1
        if g == 5:
            by_edges[len(cert.alpha.edges(adj))].append(graph)
    assert girths == {5: 6557, 7: 133, 9: 3}
    if cache_path and not cache_path.exists():
        with NamedTemporaryFile(dir=cache_path.parent, delete=False) as tmp:
            tmp.write(data)
        Path(tmp.name).replace(cache_path)
    print(f"n={N} triangle_free={len(graphs)} nonbipartite={sum(girths.values())} "
          f"odd_girth={dict(sorted(girths.items()))} selected={girths[5]} sha256={digest}",
          flush=True)
    print("population_by_edges=" + json.dumps({e: len(by_edges[e]) for e in sorted(by_edges)}),
          flush=True)
    return graphs, by_edges


class Violation(Exception):
    """The certificate checker verified a rational counterexample directly."""


class NativeKernel:
    """Optional C implementation of the same integer roots and midpoint splits."""

    def __init__(self, path):
        self.lib = ctypes.CDLL(path)
        masks = ctypes.POINTER(ctypes.c_uint16)
        ints = ctypes.POINTER(ctypes.c_int)
        self.lib.n10_init.argtypes = []
        self.lib.n10_init.restype = None
        self.lib.n10_roots.argtypes = [masks, ints]
        self.lib.n10_check_oriented.argtypes = [masks, ints]
        self.lib.n10_grid.argtypes = [ints, ctypes.c_int, ints, ints, ints]
        self.lib.n10_init()

    def roots(self, f):
        pivots = cert.alpha.pivots(N, f)
        values = (ctypes.c_int * (3**N))()
        table_type = ctypes.c_uint16 * len(f)
        peak = self.lib.n10_roots(table_type(*pivots), values)
        assert self.lib.n10_check_oriented(table_type(*f), values) == peak
        return values, peak

    def check_root(self, adj, f, values):
        index = cert.cube(N).index
        pv = cert.alpha.pivots(N, f)
        for both, total in enumerate(cert.split_sums(N, pv)):
            assert values[index[FULL] + index[both]] == total * (len(f) >> (FULL ^ both).bit_count())
        maximum, both = cert.alpha.full_support_max(N, pv)
        assert max(values[index[FULL] + k] for k in index) == maximum * len(f)
        assert values[index[FULL] + index[both]] == maximum * len(f)

        # Contract the tensor at pi_v=(v+1)/11 with a common denominator.
        # The independent right-hand side sums the selected subsets directly.
        numerators = list(range(1, N + 1))
        d = N + 1
        terms = values[:]
        for k in numerators:
            a, b, c = (d - k)**2, 2 * k * (d - k), k**2
            terms = [a * terms[i] + b * terms[i + 1] + c * terms[i + 2]
                     for i in range(0, len(terms), 3)]
        assert len(terms) == 1
        assert Fraction(terms[0], len(f) * d**(2 * N)) == cert.alpha.S_exact(adj, f, numerators, d)

    def grid(self, values, axes, peak):
        stats = cert.Statistics()
        stats.peak = peak
        if peak <= 2 * (1 << N):
            stats.histogram[0] = 1
            return stats
        cuts = (ctypes.c_int * N)()
        parents = (ctypes.c_int * 3)()
        depth = ctypes.c_int()
        if not self.lib.n10_grid(values, axes, cuts, parents, ctypes.byref(depth)):
            return None
        stats.histogram[sum(cuts)] = 1
        stats.depth = depth.value
        stats.parents.update(dict(zip(("root", "lower", "upper"), parents)))
        for v, count in enumerate(cuts):
            if count:
                stats.locations[v, Fraction(1, 2)] = count
        return stats


@cache
def load_kernel(path):
    return NativeKernel(path)


def grids(adj, f, witness, values, bound, kernel=None, peak=None):
    """Check all midpoints before studying the ten grids with one axis omitted."""
    if kernel is not None and bound == 2:
        stats = kernel.grid(values, FULL, peak)
        if stats is not None:
            def omit(axis):
                return kernel.grid(values, FULL ^ (1 << axis), peak)
            return stats, failed_omissions(stats, omit), None
        # Replay an insufficient full grid in Python to recover the exact
        # path, attempt unrestricted refinement and test any violating corner.
    return reference_grids(adj, f, witness, values, bound)


def reference_grids(adj, f, witness, values, bound):
    stats = cert.Statistics()
    try:
        valid = cert.check_rule(adj, f, witness, values, bound, stats, axes=AXES)
    except cert.InsufficientGrid as err:
        # Every coarsening also fails. Look for a certificate or a violating point.
        repair = {"full_grid_failure": str(err.__cause__ or err), "witness": witness}
        stats = cert.Statistics()
        try:
            valid = cert.check_rule(adj, f, witness, values, bound, stats)
        except ArithmeticError as difficulty:
            raise ArithmeticError(f"H={cert.to_graph6(adj)} {repair} {difficulty}") from difficulty
        if not valid:
            raise Violation
        repair["cuts"] = sorted((v, str(p)) for v, p in stats.locations)
        return stats, FULL, repair
    if not valid:
        raise Violation

    def omit(axis):
        alternate = cert.Statistics()
        try:
            bad = cert.certify(values, bound, alternate, axes=AXES - {axis}, n=N)
        except cert.InsufficientGrid:
            return None
        assert bad is None
        return alternate
    return stats, failed_omissions(stats, omit), None


def failed_omissions(stats, omit):
    # Any successful tree certifies every grid containing all of its cut axes.
    # Only omissions that hit every successful tree seen so far need a new test.
    undecided = {v for v, _ in stats.locations}
    failed = 0
    while undecided:
        axis = min(undecided)
        undecided.remove(axis)
        alternate = omit(axis)
        if alternate is None:
            failed |= 1 << axis
        else:
            undecided.intersection_update(v for v, _ in alternate.locations)
    return failed


def check_graph(job):
    graph, adj, population, seed, rules, bound, kernel_path = job
    kernel = load_kernel(kernel_path) if kernel_path else None
    start = process_time()
    edges, cycles, common = previous.features(adj)
    result = {"graph": graph, "H": cert.to_graph6(adj), "edges": edges, "cycles": cycles,
              "common_vertices": common}
    digest = sha256()
    for mode, family in enumerate(previous.FAMILIES):
        family_start = process_time()
        total = cert.Statistics()
        omissions, repairs = {}, {}
        for j, (f, witness) in enumerate(
                previous.rule_tables(adj, population, graph, rules, seed, mode, digest)):
            if kernel:
                values, peak = kernel.roots(f)
            else:
                values, peak = cert.root_values(previous.patterns(N), f), None
            if j == 0:
                now = process_time()
                if kernel:
                    kernel.check_root(adj, f, values)
                else:
                    cert.check_root(adj, f, values)
                crosscheck = process_time() - now
            try:
                stats, failed, repair = grids(adj, f, witness, values, bound, kernel, peak)
            except Violation:
                raise Violation(f"graph={graph} H={result['H']} family={family} rule={j}") from None
            total.merge(stats)
            if failed:
                omissions[j] = failed
            if repair:
                repairs[j] = repair
        count, split, cuts, depth = total.counts()
        assert count == rules
        result[family] = {"rules": count, "split": split, "cuts": cuts, "depth": depth,
                          "max_root": str(Fraction(total.peak, 1 << N)),
                          "omit_fail_masks": omissions, "full_grid_repairs": repairs,
                          "cpu_s": round(process_time() - family_start, 5),
                          "crosscheck_s": round(crosscheck, 5)}
    result["sha256"] = digest.hexdigest()
    result["cpu_s"] = round(process_time() - start, 5)
    return result


def select_graphs(by_edges, ids, args):
    if args.graphs:
        if not set(args.graphs) <= set(ids):
            raise ValueError("requested graph outside the odd-girth-five census")
        return sorted(set(args.graphs))
    if args.mode == "sample":
        return ids
    rng = random.Random(args.seed)
    return sorted(i for e in sorted(by_edges)
                  for i in rng.sample(by_edges[e], min(3, len(by_edges[e]))))


def pilot_projection(rows, by_edges, rules):
    """Weight timing estimates by the census, accounting for two first-rule cross-checks per H."""
    strata = defaultdict(list)
    for row in rows:
        strata[row["edges"]].append(row)
    fixed, rate = 0.0, 0.0
    for edges, group in sorted(strata.items()):
        cross = sum(r[f]["crosscheck_s"] for r in group for f in previous.FAMILIES)
        families = sum(r[f]["cpu_s"] for r in group for f in previous.FAMILIES)
        overhead = sum(r["cpu_s"] for r in group) - families
        weight = len(by_edges[edges]) / len(group)
        fixed += weight * (cross + overhead)
        rate += weight * (families - cross) / rules
        print(f"pilot edges={edges} graphs={len(group)}/{len(by_edges[edges])} "
              f"cpu_s_per_rule={(families-cross)/(2*rules*len(group)):.5f}")
    if set(strata) == set(by_edges):
        print(f"full_census_projected_cpu_s={fixed:.2f} + r * {rate:.2f} "
              f"with r rules per family; r=5 gives {fixed+5*rate:.2f}")


def open_checkpoint(path, args, selected, graphs):
    """Each complete graph commits atomically. A checkpoint belongs to exactly one design."""
    db = sqlite3.connect(path or ":memory:")
    population = "".join(f"{i} {cert.to_graph6(graphs[i])}\n" for i in selected).encode("ascii")
    config = json.dumps([1, args.mode, args.seed, args.rules, str(args.bound),
                         sha256(population).hexdigest()])
    with db:
        db.execute("CREATE TABLE IF NOT EXISTS design (id INTEGER PRIMARY KEY, config TEXT)")
        db.execute("INSERT OR IGNORE INTO design VALUES (1, ?)", (config,))
        if db.execute("SELECT config FROM design WHERE id=1").fetchone() != (config,):
            raise ValueError("checkpoint belongs to a different survey design")
        db.execute("CREATE TABLE IF NOT EXISTS results (graph INTEGER PRIMARY KEY, row TEXT)")
    return db


def report(rows):
    for family in previous.FAMILIES:
        group = [r[family] for r in rows]
        misses = Counter(v for s in group for mask in s["omit_fail_masks"].values()
                         for v in range(N) if mask >> v & 1)
        print(f"{family} rules={sum(s['rules'] for s in group)} split={sum(s['split'] for s in group)} "
              f"max_root={max(Fraction(s['max_root']) for s in group)} "
              f"full_grid_repairs={sum(len(s['full_grid_repairs']) for s in group)} "
              f"failures_by_omitted_axis={[misses[v] for v in range(N)]}")
    print(f"graphs_verified={len(rows)} graph_cpu_s={sum(r['cpu_s'] for r in rows):.3f}")


def replay_tables(row, population, seed):
    adj = from_graph6(row["H"])
    digest = sha256()
    tables = {family: list(previous.rule_tables(adj, population, row["graph"], row[family]["rules"],
                                               seed, mode, digest))
              for mode, family in enumerate(previous.FAMILIES)}
    assert digest.hexdigest() == row["sha256"]
    return tables


def surviving_coefficient(values, axes):
    try:
        bad = cert.certify(values, Fraction(2), cert.Statistics(), axes=axes, n=N)
    except cert.InsufficientGrid as err:
        return str(err)
    assert bad is None
    return None


def minimum_grid(rows, population, seed):
    """One omitted-axis witness forces that axis in every common midpoint grid."""
    sources = {}
    for row in rows:
        for family in previous.FAMILIES:
            if row[family]["full_grid_repairs"]:
                print(f"no common coordinate-midpoint grid: graph={row['graph']} family={family} "
                      f"repairs={row[family]['full_grid_repairs']}")
                return
            for j, mask in row[family]["omit_fail_masks"].items():
                for v in range(N):
                    if mask >> v & 1:
                        sources.setdefault(v, (row, family, int(j)))
    for v, (row, family, j) in sorted(sources.items()):
        f, witness = replay_tables(row, population, seed)[family][j]
        values = cert.root_values(previous.patterns(N), f)
        cert.check_root(from_graph6(row["H"]), f, values)
        failure = surviving_coefficient(values, AXES - {v})
        assert failure and surviving_coefficient(values, AXES) is None
        print(f"omitted={v} graph={row['graph']} H={row['H']} family={family} rule={j} "
              f"witness={witness} {failure}")

    mandatory = sum(1 << v for v in sources)
    candidates = sorted((m for m in range(FULL + 1) if m & mandatory == mandatory),
                        key=lambda m: (m.bit_count(), m))
    for m in candidates:
        axes = {v for v in range(N) if m >> v & 1}
        # The per-rule tests have decided every set with zero or one omitted axis.
        if len(AXES - axes) >= 2:
            failed = multi_omission_witness(rows, population, seed, axes)
            if failed:
                print(f"insufficient_axes={sorted(axes)} {failed}")
                continue
        print(f"mandatory_axes={sorted(sources)} minimum_midpoint_axes={sorted(axes)} "
              f"minimum_boxes={2**len(axes)}")
        return
    raise AssertionError("the all-midpoint grid was certified for every sampled rule")


def multi_omission_witness(rows, population, seed, axes):
    """If several single omissions pass globally, test candidate combinations in full."""
    for row in rows:
        tables = replay_tables(row, population, seed)
        for family, sample in tables.items():
            if row[family]["split"] == 0:
                continue
            for j, (f, witness) in enumerate(sample):
                values = cert.root_values(previous.patterns(N), f)
                failure = surviving_coefficient(values, axes)
                if failure:
                    return (f"graph={row['graph']} H={row['H']} family={family} rule={j} "
                            f"witness={witness} {failure}")
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("pilot", "sample"))
    parser.add_argument("--rules", type=int, required=True, help="distinct rules per graph and family")
    parser.add_argument("--seed", type=int, default=530)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--kernel", type=Path, help="use the compiled girth5_n10.c shared library")
    parser.add_argument("--census-cache", type=Path, help="reuse the canonical graph6 census")
    parser.add_argument("--checkpoint", type=Path, help="resume complete graph rows from SQLite")
    parser.add_argument("--graphs", nargs="+", type=int, help="replay canonical graph IDs")
    parser.add_argument("--minimum", action="store_true",
                        help="also determine the minimum common grid for a --graphs replay")
    parser.add_argument("--bound", type=Fraction, default=Fraction(2))
    args = parser.parse_args()
    if min(args.jobs, args.rules) < 1:
        parser.error("jobs and rules must be positive")
    start = monotonic()
    graphs, by_edges = census(args.census_cache)
    population = sorted(i for group in by_edges.values() for i in group)
    selected = select_graphs(by_edges, population, args)
    print(f"mode={args.mode} graphs={len(selected)} seed={args.seed} rules_per_family={args.rules} "
          f"bound={args.bound} midpoint_axes=all boxes=1024 jobs={args.jobs}", flush=True)
    # A replay of any main-survey subset computes the same graph jobs, so it can
    # contribute its rows to the full checkpoint or read rows produced earlier.
    db = open_checkpoint(args.checkpoint, args, population if args.mode == "sample" else selected,
                         graphs)
    wanted = set(selected)
    saved = {i: line for i, line in db.execute("SELECT graph, row FROM results") if i in wanted}
    kernel_path = str(args.kernel.resolve()) if args.kernel else None
    jobs = [(i, graphs[i], len(graphs), args.seed, args.rules, args.bound, kernel_path)
            for i in selected if i not in saved]
    print(f"cached={len(saved)} to_compute={len(jobs)}", flush=True)
    print(f"new_rows_backend={'C' if kernel_path else 'Python'}", flush=True)
    if jobs:
        if kernel_path:
            cert.cube(N)
        else:
            previous.patterns(N)
    pool = Pool(args.jobs) if jobs and args.jobs > 1 else None
    rows = []
    try:
        fresh = pool.imap(check_graph, jobs) if pool else map(check_graph, jobs)
        for i in selected:
            if i in saved:
                line = saved[i]
                row = json.loads(line)
            else:
                row = next(fresh)
                line = json.dumps(row, separators=(",", ":"))
                assert row["graph"] == i
                with db:
                    inserted = db.execute("INSERT OR IGNORE INTO results VALUES (?, ?)", (i, line))
                    if not inserted.rowcount:
                        line, = db.execute("SELECT row FROM results WHERE graph=?", (i,)).fetchone()
                        row = json.loads(line)
            assert row["graph"] == i and row["H"] == cert.to_graph6(graphs[i])
            assert all(row[f]["rules"] == args.rules for f in previous.FAMILIES)
            print(line, flush=True)
            rows.append(row)
    except Violation as err:
        print(f"VIOLATION VERIFIED {err}", flush=True)
        return 1
    finally:
        if pool:
            pool.terminate()
            pool.join()
        db.close()
    report(rows)
    if args.mode == "pilot":
        pilot_projection(rows, by_edges, args.rules)
    elif not args.graphs:
        manifest = "".join(f"{r['graph']} {r['H']} {r['sha256']}\n" for r in rows)
        digest = sha256(manifest.encode("ascii")).hexdigest()
        if args.seed == 530 and args.rules == 8:
            assert digest == MAIN_TABLES_SHA256
        print(f"rule_table_manifest_sha256={digest}")
    if args.bound == 2 and (not args.graphs or args.minimum):
        minimum_grid(rows, len(graphs), args.seed)
    print(f"wall_s={monotonic()-start:.3f}")
    print("ALL VERIFIED")
    return 0


if __name__ == "__main__":
    sys.exit(main())

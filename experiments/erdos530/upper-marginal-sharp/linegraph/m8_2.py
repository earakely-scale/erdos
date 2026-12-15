"""Enumerate and certify five-vertex, eight-edge star orbits, with an atomic checkpoint per orbit."""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor, as_completed
from fractions import Fraction
from functools import cache
import gzip
from hashlib import sha256
from itertools import chain, islice
import json
from pathlib import Path
import sys
from tempfile import NamedTemporaryFile
from time import process_time
from typing import NamedTuple

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from alpha2 import girth5
from linegraph import enum_star


class Instance(NamedTuple):
    name: str
    tag: str
    orbits: int
    automorphisms: int
    class_lower_bound: int


GRAPH = "H5:m8#2"
N_ORBITS = 996
INSTANCES = {
    "H5:m8#1": Instance("H5:m8#1", "m8_1", 2382, 4, 152348),
    GRAPH: Instance(GRAPH, "m8_2", N_ORBITS, 8, 76493),
}
DEFAULT = INSTANCES[GRAPH]


@cache
def inputs(instance=DEFAULT):
    graph = enum_star.StarEnumerator(instance.name)
    assert graph.m == 8 and len(graph.orbits) == instance.orbits
    assert len(graph.maps) == instance.automorphisms
    assert all(len(orbit.stabilizer) == 1 for orbit in graph.orbits)
    return graph, girth5.split_patterns(graph.m)


class SplitAverages:
    """Sum the accepted checker's unordered split groups using integer NumPy arrays."""

    def __init__(self, groups):
        import numpy as np

        pairs = [(x, y) for _, group, _ in groups for x, y in group]
        self.left, self.right = np.asarray(pairs, dtype=np.intp).T
        self.union = self.left | self.right
        lengths = np.array([len(group) for _, group, _ in groups])
        self.starts = np.cumsum(lengths) - lengths
        self.scale = np.array([scale for _, _, scale in groups], dtype=np.int64)
        assert (lengths * self.scale == girth5.SIZE).all()
        self.bits = np.array([i.bit_count() for i in range(girth5.SIZE)], dtype=np.int64)

    def values(self, table):
        import numpy as np

        pivots = np.asarray(girth5.alpha.pivots(8, table))
        masks = pivots[self.left] & pivots[self.right] & self.union
        # A group's scaled sum is at most 8 * 256. Subdivisions use Python integers.
        sums = np.add.reduceat(self.bits[masks], self.starts)
        return (sums * self.scale).tolist()


@cache
def split_averages(instance=DEFAULT):
    _, groups = inputs(instance)
    return SplitAverages(groups)


def encode(data):
    return json.dumps(data, separators=(",", ":")).encode("ascii")


def write_atomic(path, data):
    with NamedTemporaryFile(dir=path.parent, prefix=path.name + ".", suffix=".tmp", delete=False) as f:
        f.write(data)
    Path(f.name).replace(path)


def class_key(table, choices):
    """Within one star orbit the unresolved local winners distinguish the classes."""
    key = 0
    for j, (a, b) in enumerate(choices):
        winner = table[a | b]
        assert winner == a or winner == b
        if winner == b:
            key |= 1 << j
    return key


def verify_witness(rule, bad, bound):
    pi, value = bad
    if all(x in (0, 1) for x in pi):
        retained = sum(1 << i for i, x in enumerate(pi) if x)
        direct = rule.table[retained].bit_count()
    else:
        direct = girth5.direct_value(rule.table, pi)
    assert direct == value > bound
    return f"weights={rule.weights} pi={tuple(map(str, pi))} value={value} bound={bound}"


def checkpoint(directory, orbit, instance=DEFAULT):
    # Keep existing wheel runs resumable and separate the two graphs in a shared directory.
    prefix = "orbit" if instance == DEFAULT else f"{instance.tag}-orbit"
    return directory / f"{prefix}-{orbit:03d}.json"


def read_row(directory, orbit, instance=DEFAULT):
    record = json.loads(checkpoint(directory, orbit, instance).read_bytes())
    row = record["row"]
    assert record["sha256"] == sha256(encode(row)).hexdigest()
    assert (row["graph"], row["orbit"], row["bound"]) == (instance.name, orbit, 2)
    assert row["classes"] == row["certified"] == len(row["keys"]) > 0
    assert row["labelled"] == instance.automorphisms * row["classes"]
    assert row["keys"] == sorted(set(row["keys"]))
    assert 0 <= row["split"] <= row["certified"] and row["cuts"] >= row["split"]
    return row


def run_orbit(directory, orbit, instance=DEFAULT):
    graph, groups = inputs(instance)
    averages = split_averages(instance)
    layers = graph.orbits[orbit].layers
    _, _, choices, _ = graph._comparisons(layers)
    enum_stats, cert_stats = Counter(), girth5.Statistics()
    keys, labelled = [], 0
    cert_cpu = 0.0
    start = process_time()
    for rule in graph.rules(orbit, enum_stats):
        keys.append(class_key(rule.table, choices))
        labelled += rule.orbit_size
        tick = process_time()
        values = averages.values(rule.table)
        if len(keys) == 1:
            assert values == girth5.root_values(groups, rule.table)
        bad = girth5.certify(values, 2, cert_stats, n=graph.m)
        if bad is not None:
            raise ValueError(f"odd-set violation, orbit {orbit}: {verify_witness(rule, bad, 2)}")
        cert_cpu += process_time() - tick
    enum_cpu = process_time() - start - cert_cpu
    certified, split, cuts, depth = cert_stats.counts()
    assert certified == len(set(keys)) == len(keys) == enum_stats["classes"]
    assert labelled == len(graph.maps) * certified and certified > 0
    row = dict(graph=instance.name, orbit=orbit, bound=2, coefficients="batched",
               layers=layers, choices=choices,
               keys=sorted(keys), classes=len(keys), labelled=labelled, certified=certified,
               split=split, cuts=cuts, depth=depth, enum_cpu_s=round(enum_cpu, 6),
               cert_cpu_s=round(cert_cpu, 6))
    record = dict(row=row, sha256=sha256(encode(row)).hexdigest())
    write_atomic(checkpoint(directory, orbit, instance), encode(record))
    return orbit, certified


def run(args, instance=DEFAULT):
    start, stop = args.orbits
    args.directory.mkdir(parents=True, exist_ok=True)
    pending = []
    classes = completed = 0
    for orbit in range(start, stop):
        if checkpoint(args.directory, orbit, instance).exists():
            classes += read_row(args.directory, orbit, instance)["classes"]
            completed += 1
        else:
            pending.append(orbit)
    print(f"{instance.name} orbits=[{start},{stop}) resumed={completed} pending={len(pending)}", flush=True)
    if pending:
        with ProcessPoolExecutor(max_workers=args.jobs) as pool:
            jobs = [pool.submit(run_orbit, args.directory, i, instance) for i in pending]
            try:
                for job in as_completed(jobs):
                    _, count = job.result()
                    classes += count
                    completed += 1
                    if completed % 100 == 0:
                        print(f"completed={completed} certified_classes={classes}", flush=True)
            except BaseException:
                for job in jobs:
                    job.cancel()
                raise
    print(f"orbits={completed} enumerated={classes} certified={classes} rc=0")
    return 0


def collect(args, instance=DEFAULT):
    graph, _ = inputs(instance)
    args.output.mkdir(parents=True, exist_ok=True)
    counters = ("classes", "labelled", "certified", "split", "cuts", "enum_cpu_s", "cert_cpu_s")
    columns = ("orbit", "verdict", *counters, "depth", "coefficients")
    totals = Counter()
    catalog = [encode(dict(graph=instance.name, edges=graph.edges, orbits=instance.orbits, bound=2))]
    tsv = ["\t".join(columns)]
    for i in range(instance.orbits):
        row = read_row(args.directory, i, instance)
        assert tuple(row["layers"]) == graph.orbits[i].layers
        _, _, choices, _ = graph._comparisons(graph.orbits[i].layers)
        assert list(map(tuple, row["choices"])) == choices
        assert 0 <= row["keys"][0] <= row["keys"][-1] < 1 << len(choices)
        row.setdefault("coefficients", "reference")
        row["verdict"] = "pass"
        tsv.append("\t".join(str(row[k]) for k in columns))
        catalog.append(encode([i, row["layers"], row["choices"], row["keys"]]))
        totals.update({k: row[k] for k in counters})
    assert totals["classes"] == totals["certified"] >= instance.class_lower_bound
    table = args.output / f"{instance.tag}_orbits.tsv"
    write_atomic(table, ("\n".join(tsv) + "\n").encode("ascii"))
    data = b"\n".join(catalog) + b"\n"
    path = args.output / f"{instance.tag}_classes.jsonl.gz"
    write_atomic(path, gzip.compress(data, mtime=0))
    print(f"{instance.name} orbits={instance.orbits} bound=2 classes={totals['classes']} "
          f"labelled={totals['labelled']} certified={totals['certified']}")
    print(f"classes_needing_subdivision={totals['split']} bisections={totals['cuts']} "
          f"enum_cpu_s={totals['enum_cpu_s']:.3f} cert_cpu_s={totals['cert_cpu_s']:.3f} "
          f"total_cpu_s={totals['enum_cpu_s'] + totals['cert_cpu_s']:.3f}")
    print(f"uncompressed_class_list_sha256={sha256(data).hexdigest()}")
    print("all orbit checkpoints verified; rc=0")
    return 0


def negative(count, instance=DEFAULT):
    graph, groups = inputs(instance)
    averages = split_averages(instance)
    bound, tested, failures = Fraction(19, 10), 0, 0
    rules = chain.from_iterable(graph.rules(i) for i in range(instance.orbits))
    for rule in islice(rules, count):
        tested += 1
        values = averages.values(rule.table)
        assert values == girth5.root_values(groups, rule.table)
        bad = girth5.certify(values, bound, girth5.Statistics(), n=graph.m)
        if bad is not None:
            witness = verify_witness(rule, bad, bound)
            if failures == 0:
                assert girth5.direct_value(rule.table, bad[0]) == bad[1]
                print(f"first failure: {witness}")
            failures += 1
    assert failures == tested and tested > 0
    print(f"bound={bound} checked={tested} directly_verified_failures={failures} rc=1")
    return 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--graph", choices=INSTANCES, default=GRAPH)
    sub = parser.add_subparsers(dest="command", required=True)
    census = sub.add_parser("run", help="resume the requested half-open orbit range")
    census.add_argument("directory", type=Path)
    census.add_argument("--orbits", nargs=2, type=int, metavar=("START", "STOP"))
    census.add_argument("--jobs", type=int, default=1)
    pack = sub.add_parser("collect", help="verify all checkpoints and export the catalog and TSV")
    pack.add_argument("directory", type=Path)
    pack.add_argument("output", type=Path)
    neg = sub.add_parser("negative", help="run the weakened bound, exit 1 on verified failures")
    neg.add_argument("--classes", type=int, default=500)
    args = parser.parse_args()
    instance = INSTANCES[args.graph]
    if args.command == "run":
        if args.orbits is None:
            args.orbits = (0, instance.orbits)
        if not (0 <= args.orbits[0] < args.orbits[1] <= instance.orbits and args.jobs > 0):
            parser.error(f"specify a nonempty range inside [0,{instance.orbits}) and a positive worker count")
        return run(args, instance)
    if args.command == "collect":
        return collect(args, instance)
    if args.classes < 1:
        parser.error("--classes must be positive")
    return negative(args.classes, instance)


if __name__ == "__main__":
    sys.exit(main())

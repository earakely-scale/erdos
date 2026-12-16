"""Reproducible terminal-graph census on four families of Sidon targets."""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import itertools
import json
import math
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import census
import chain
import fastrefine
import sidon


SIZES = (1000, 2000, 4000)
SEEDS = (530, 531, 532)
FAMILY_SIZES = {"perturbed": 8, "affine": 10, "blocks": 12, "greedy": 10}


def affine_parameters(rng, modulus):
    while True:
        multiplier = rng.randrange(1, modulus)
        if math.gcd(multiplier, modulus) == 1:
            return multiplier, rng.randrange(modulus)


def complete(M, retained, rng):
    """Greedily extend a fixed Sidon subset, allowing deleted points back in."""
    points = list(retained)
    sums = {a + b for a, b in itertools.combinations_with_replacement(points, 2)}
    order = sorted(set(range(1, M + 1)).difference(points))
    rng.shuffle(order)
    for x in order:
        if 2 * x in sums or any(x + a in sums for a in points):
            continue
        sums.update(x + a for a in points)
        sums.add(2 * x)
        points.append(x)
    return sorted(points)


def make_targets(M):
    rng = random.Random(530_000 + M)
    primes = [p for p in range(2, math.isqrt(M + 1) + 1)
              if all(p % d for d in range(2, math.isqrt(p) + 1))]
    p_singer = max(p for p in primes if p * p + p + 1 <= M)
    p_bose = max(p for p in primes if p * p - 1 <= M)
    singer, modulus = sidon.singer(p_singer)
    bose, bose_modulus = sidon.bose_chowla(p_bose)
    h = math.ceil(math.sqrt(M) ** 0.875)
    seen = set()
    targets = []

    def add(family, points, **construction):
        assert points == sorted(set(points)) and 1 <= points[0] <= points[-1] <= M
        assert sidon.is_sidon(points), (family, construction)
        if tuple(points) in seen or len(points) <= h:
            return False
        seen.add(tuple(points))
        targets.append(dict(M=M, family=family, target=points, construction=construction))
        return True

    for source, residues, n in (("singer", singer, modulus), ("bose", bose, bose_modulus)):
        original = [r + 1 for r in residues]
        for k in (1, 2, 4, 8):
            for _ in range(2000):
                removed = sorted(rng.sample(original, k))
                retained = sorted(set(original).difference(removed))
                points = complete(M, retained, rng)
                if set(removed).difference(points) and add(
                        "perturbed", points, source=source, modulus=n, removed=removed):
                    break
            else:
                raise ValueError(f"no changed {source} target at M={M}, k={k}")

    for _ in range(FAMILY_SIZES["affine"]):
        while True:
            a, b = affine_parameters(rng, modulus)
            points = sorted(1 + (a * x + b) % modulus for x in singer)
            if add("affine", points, modulus=modulus, multiplier=a, shift=b):
                break

    # Small, distinct blocks from a cyclic Sidon set. Moving selected blocks
    # by one period preserves their residues and creates gaps in the union.
    small_p = min(p for p in primes if p + 1 >= h + 2)
    short, period = sidon.singer(small_p)
    for count in (2, 3, 4):
        for _ in range(4):
            while True:
                a, b = affine_parameters(rng, period)
                blocks = [[] for _ in range(count)]
                for x in short:
                    r = (a * x + b) % period
                    blocks[r * count // period].append(r + 1)
                if min(map(len, blocks)) < 2:
                    continue
                liftable = [i for i, block in enumerate(blocks) if max(block) + period <= M]
                if not liftable:
                    continue
                lifted = sorted(rng.sample(liftable, rng.randint(1, min(count - 1, len(liftable)))))
                points = sorted(y + (period if i in lifted else 0)
                                for i, block in enumerate(blocks) for y in block)
                if add("blocks", points, modulus=period, multiplier=a, shift=b,
                       blocks=count, lifted=lifted):
                    break

    greedy_seed = 530
    while sum(t["family"] == "greedy" for t in targets) < FAMILY_SIZES["greedy"]:
        add("greedy", sidon.greedy_sidon(M, random.Random(greedy_seed)), seed=greedy_seed)
        greedy_seed += 1
    assert Counter(t["family"] for t in targets) == FAMILY_SIZES
    return targets


def initial_loads(container):
    quads = fastrefine.additive_quads(container)
    pairs, vertices = Counter(), Counter()
    for quad in quads:
        pairs.update(itertools.combinations(quad, 2))
        vertices.update(quad)
    return len(quads), max(pairs.values(), default=0), max(vertices.values(), default=0)


def check_certificate(proof):
    """Reconstruct the saved induced graph and its exact fractional point."""
    U = set(proof["vertices"])
    adj = {v: set() for v in U}
    for a, b in proof["edges"]:
        adj[a].add(b)
        adj[b].add(a)
    if proof["kind"].startswith("W"):
        hub = proof["hub"]
        rim = U - {hub}
        assert proof["kind"] == f"W{len(rim)}" and len(rim) % 2 and len(rim) >= 5
        assert adj[hub] == rim and rim in census.holes(rim, census.sub(rim, adj), len(rim))
        value, alpha = census.wheel_point(rim, hub, adj)
    else:
        assert proof["kind"] == f"C{len(U)}bar" and len(U) % 2 and len(U) >= 7
        assert U in census.odd_antiholes(U, adj, len(U))
        value, alpha = census.antihole_point(U, adj)
    return str(value), alpha


def graph_record(stage, level, U, adj):
    U = set(U)
    report = census.hperfect_report(U, adj, kmax_count=len(U))
    assert report["maxdeg"] < level <= 6  # Cbar_k needs k-3 neighbours.
    odd = {k: n for k, n in report["holes"].items() if k % 2}
    wheels = {k: n for k, n in report["wheels_antiholes"].items() if k.startswith("W")}
    row = dict(stage=stage, L=level, n=len(U), e=report["e"], delta=report["maxdeg"],
               odd_holes=odd, antiholes=report["antiholes"], wheels=wheels,
               verdict=report["certified"])
    assert bool(wheels or row["antiholes"]) == (row["verdict"] == "NOT h-perfect")
    if row["verdict"] == "NOT h-perfect":
        holes = [H for H in census.holes(U, adj, len(U)) if len(H) % 2]
        anti = [H for k in report["antiholes"] for H in census.odd_antiholes(U, adj, k)]
        row["certificates"] = []
        for kind, support in sorted(census.obstructions(U, adj, holes, anti),
                                    key=lambda hit: (hit[0], sorted(hit[1]))):
            edges = [[a, b] for a, b in itertools.combinations(sorted(support), 2) if b in adj[a]]
            proof = dict(kind=kind, vertices=sorted(support), edges=edges)
            if kind.startswith("W"):
                proof["hub"], = [v for v in support if len(adj[v] & support) == len(support) - 1]
            proof["value"], proof["alpha"] = check_certificate(proof)
            row["certificates"].append(proof)
        assert row["certificates"]
    return row


def run_target(target):
    M, points = target["M"], target["target"]
    trials = []
    for seed in SEEDS:
        s = chain.stages(M, points, seed=seed)
        adj = {v: set() for v in s["U1"]}
        for a, b in s["E1"]:
            adj[a].add(b)
            adj[b].add(a)
        graphs = [graph_record("second", s["L1"], s["U1"], adj)]
        nq, pair_load, vertex_load = initial_loads(s["C2"])
        for level in range(2, 7):
            U, adj, _, _, _, _, count = fastrefine.refine(s["C2"], points, level)
            assert count == nq
            graphs.append(graph_record("final", level, U, adj))
        trials.append(dict(seed=seed, T=s["T"], C1=len(s["C1"]), C2=len(s["C2"]),
                           quads=nq, pair_load=pair_load, vertex_load=vertex_load, graphs=graphs))
    assert len({tuple(row["T"]) for row in trials}) == len(SEEDS)
    return dict(target, trials=trials)


def run(args):
    targets = make_targets(args.M)[args.start:args.stop]
    if args.workers == 1:
        for target in targets:
            print(json.dumps(run_target(target), separators=(",", ":")), flush=True)
    else:
        with ProcessPoolExecutor(args.workers) as pool:
            for row in pool.map(run_target, targets):
                print(json.dumps(row, separators=(",", ":")), flush=True)


def check_greedy_control(M, trial):
    """Compare the overlapping target/sample against the original six rows."""
    with Path(__file__).with_name(f"census_{M}.log").open() as lines:
        archived = [json.loads(line) for line in lines if line.startswith("{")]
    reference = [g for g in archived if g["target"] == "greedy(seed=530, #0)"]
    assert trial["seed"] == 530 and len(reference) == len(trial["graphs"]) == 6
    for g, ref in zip(trial["graphs"], reference):
        assert all(g[k] == ref[k] for k in ("stage", "L", "n", "e", "antiholes"))
        assert g["delta"] == ref["maxdeg"] and g["verdict"] == ref["certified"]
        assert g["odd_holes"] == {k: n for k, n in ref["holes"].items() if int(k) % 2}
        assert g["wheels"] == {k: n for k, n in ref["wheels_antiholes"].items() if k.startswith("W")}
        assert all(trial[k] == ref[k] for k in ("C1", "C2"))
        if g["stage"] == "final":
            assert trial["quads"] == ref["quads"]


def read_logs(paths):
    by_size = {}
    for path in paths:
        with path.open() as lines:
            for line in lines:
                row = json.loads(line)
                points = tuple(row["target"])
                group = by_size.setdefault(row["M"], {})
                assert points not in group, "duplicate target"
                group[points] = row
    assert by_size
    records = []
    for M, group in sorted(by_size.items()):
        assert M in SIZES and len(group) == sum(FAMILY_SIZES.values())
        for expected in make_targets(M):
            row = group[tuple(expected["target"])]
            assert all(row[k] == v for k, v in expected.items())
            h = math.ceil(math.sqrt(M) ** 0.875)
            assert [t["seed"] for t in row["trials"]] == list(SEEDS)
            for t in row["trials"]:
                assert t["T"] == sorted(random.Random(t["seed"]).sample(row["target"], h))
                assert [(g["stage"], g["L"]) for g in t["graphs"]] == (
                    [("second", 3)] + [("final", L) for L in range(2, 7)])
                for g in t["graphs"]:
                    assert g["verdict"] in ("h-perfect", "NOT h-perfect", "undecided")
                    assert g["delta"] < g["L"] and 2 * g["e"] <= g["n"] * g["delta"]
                    if (g["stage"] == "final" and t["pair_load"] < g["L"] ** 2
                            and t["vertex_load"] < g["L"] ** 3):
                        assert (g["n"], g["e"]) == (t["C2"], 0)
                    proofs = g.get("certificates", [])
                    assert bool(proofs) == (g["verdict"] == "NOT h-perfect")
                    assert bool(proofs) == bool(g["wheels"] or g["antiholes"])
                    for proof in proofs:
                        assert check_certificate(proof) == (proof["value"], proof["alpha"])
            if row["family"] == "greedy" and row["construction"]["seed"] == 530:
                check_greedy_control(M, row["trials"][0])
            records.append(row)
    return records


def counts(graphs, key, prefix):
    totals = Counter()
    for g in graphs:
        totals.update(g[key])
    return ", ".join(f"{prefix}{k}×{n}" for k, n in sorted(
        totals.items(), key=lambda item: int(item[0].lstrip("W")))) or "0"


def table_row(*cells):
    print("| " + " | ".join(map(str, cells)) + " |")


def summarize(args):
    records = read_logs(args.logs)
    if args.loads:
        table_row("M", "Family", "Target index", "Pair load (530/531/532)", "Vertex load (530/531/532)")
        table_row("---:", "---", "---:", "---", "---")
        for M, rows in itertools.groupby(records, key=lambda row: row["M"]):
            for i, row in enumerate(rows):
                loads = ["/".join(str(t[k]) for t in row["trials"]) for k in ("pair_load", "vertex_load")]
                table_row(M, row["family"], i, *loads)
        return
    table_row("M", "Family", "Targets", "Graphs", "Odd holes", "Antiholes", "Wheels",
              "Max Δ", "h-perfect", "Non-h-perfect", "Undecided", "Max pair load", "Max vertex load")
    table_row("---:", "---", *["---:"] * 11)
    for (M, family), group in itertools.groupby(records, key=lambda r: (r["M"], r["family"])):
        targets = list(group)
        trials = [t for row in targets for t in row["trials"]]
        graphs = [g for t in trials for g in t["graphs"]]
        verdicts = Counter(g["verdict"] for g in graphs)
        table_row(M, family, len(targets), len(graphs), counts(graphs, "odd_holes", "C"),
                  counts(graphs, "antiholes", "C̄"), counts(graphs, "wheels", ""),
                  max(g["delta"] for g in graphs), verdicts["h-perfect"], verdicts["NOT h-perfect"],
                  verdicts["undecided"], max(t["pair_load"] for t in trials),
                  max(t["vertex_load"] for t in trials))
    print()
    table_row("Stage", "L", "Graphs", "With edges", "Max edges", "Max Δ", "Odd holes",
              "Pair load ≥ L²", "Vertex load ≥ L³")
    table_row("---", *["---:"] * 8)
    trials = [t for row in records for t in row["trials"]]
    for i in range(6):
        graphs = [t["graphs"][i] for t in trials]
        stage, level = graphs[0]["stage"], graphs[0]["L"]
        loads = ("—", "—") if stage == "second" else (
            sum(t["pair_load"] >= level ** 2 for t in trials),
            sum(t["vertex_load"] >= level ** 3 for t in trials))
        table_row(stage, level, len(graphs), sum(g["e"] > 0 for g in graphs),
                  max(g["e"] for g in graphs), max(g["delta"] for g in graphs),
                  counts(graphs, "odd_holes", "C"), *loads)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    runner = commands.add_parser("run", help="write one JSON line per target")
    runner.add_argument("M", type=int, choices=SIZES)
    runner.add_argument("--workers", type=int, default=1)
    runner.add_argument("--start", type=int, default=0, help="first target index (inclusive)")
    runner.add_argument("--stop", type=int, default=sum(FAMILY_SIZES.values()),
                        help="last target index (exclusive)")
    summary = commands.add_parser("summary", help="check complete logs and write Markdown tables")
    summary.add_argument("logs", type=Path, nargs="+")
    summary.add_argument("--loads", action="store_true", help="print loads for each target and sample")
    args = parser.parse_args()
    if args.command == "summary":
        summarize(args)
    else:
        if args.workers < 1:
            runner.error("--workers must be positive")
        if not 0 <= args.start < args.stop <= sum(FAMILY_SIZES.values()):
            runner.error("target indices must satisfy 0 <= start < stop <= 40")
        run(args)

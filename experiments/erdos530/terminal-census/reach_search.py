"""Seeded local search on Sidon targets and first-reduction seeds for Erdős #530.

Run e.g. python3 -IB reach_search.py 500 --restart 0, or verify a saved JSONL
log with python3 -IB reach_search.py --verify reach_500_0.jsonl.
"""
import argparse
from collections import Counter
from itertools import combinations_with_replacement
import json
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import census
from chain import stages
from fastrefine import refine
from sidon import is_sidon, targets


BUDGET = {500: 256, 1000: 128, 2000: 64}
STAGES = ("second", "final2", "final3")
SCORE = ("e", "c4_p4", "odd", "wheels", "antiholes")


def measure(vertices, adj, level):
    """Census one graph, counting paths by their number of vertices."""
    vertices = set(vertices)
    report = census.hperfect_report(vertices, adj, kmax_count=len(vertices))
    assert report["maxdeg"] < level <= 3
    cycles = Counter()
    p4 = longest_path = 0
    for comp in census.components(vertices, adj):
        size = len(comp)
        # A connected graph with maximum degree two is a path or a cycle.
        if all(len(adj[v]) == 2 for v in comp):
            cycles[size] += 1
            longest_path = max(longest_path, size - 1)
            if size >= 5:
                p4 += size
        else:
            longest_path = max(longest_path, size)
            p4 += max(0, size - 3)
    assert {k: count for k, count in cycles.items() if k >= 4} == report["holes"]
    wheels = sum(count for kind, count in report["wheels_antiholes"].items()
                 if kind.startswith("W"))
    odd = sum(count for k, count in report["holes"].items() if k % 2)
    metrics = dict(n=report["n"], e=report["e"], maxdeg=report["maxdeg"],
                   c4=cycles[4], p4=p4, c4_p4=cycles[4] + p4, odd=odd,
                   wheels=wheels, antiholes=sum(report["antiholes"].values()),
                   longest_path=longest_path, longest_cycle=max(cycles, default=0))
    # The supported levels exclude wheel hubs and odd antiholes of order >= 7.
    assert wheels == metrics["antiholes"] == 0 and report["certified"] == "h-perfect"
    hit = None
    if odd:
        holes = sorted(sorted(h) for h in census.holes(vertices, adj, len(vertices))
                       if len(h) >= 5 and len(h) % 2)
        assert len(holes) == odd
        certificates = []
        for hole in holes:
            edges = [[v, w] for v in hole for w in hole if v < w and w in adj[v]]
            certificates.append(dict(vertices=hole, induced_edges=edges))
        hit = dict(census=report, odd_holes=certificates)
    return metrics, hit


def evaluate(M, target, seed):
    assert target == sorted(set(target)) and 1 <= min(target) <= max(target) <= M
    assert is_sidon(target)
    s = stages(M, target, seed=seed)
    adj = {v: set() for v in s["U1"]}
    for edge in s["E1"]:
        a, b = edge
        adj[a].add(b)
        adj[b].add(a)
    graphs = [measure(s["U1"], adj, s["L1"])]
    for level in (2, 3):
        U, adj, *_ = refine(s["C2"], target, level)
        graphs.append(measure(U, adj, level))
    metrics = {stage: stats for stage, (stats, _) in zip(STAGES, graphs)}
    hits = {stage: hit for stage, (_, hit) in zip(STAGES, graphs) if hit}
    score = [sum(stats[key] for stats in metrics.values()) for key in SCORE]
    return s["T"], metrics, hits, score


def extension(M, base, excluded, rng):
    """Try the sites in random order until adding one preserves every pair sum."""
    sums = {a + b for a, b in combinations_with_replacement(base, 2)}
    sites = sorted(set(range(1, M + 1)) - excluded)
    rng.shuffle(sites)
    for x in sites:
        if 2 * x not in sums and all(x + y not in sums for y in base):
            return sorted([*base, x])
    return None


def propose(M, current, seed, h, seen, rng):
    for _ in range(256):
        move = rng.choice(("add", "remove", "swap", "swap", "reseed"))
        target, next_seed = current, seed
        if move == "reseed":
            if len(target) == h:
                continue
            next_seed = rng.getrandbits(32)
        else:
            if move == "remove" and len(current) == h:
                continue
            base = current.copy()
            if move in ("remove", "swap"):
                base.pop(rng.randrange(len(base)))
            target = base if move == "remove" else extension(M, base, set(current), rng)
            if target is None:
                continue
        # Different seeds can pick exactly the same T. Skip repeated effective
        # states, and check this preview against the T actually returned by stages.
        T = sorted(random.Random(next_seed).sample(target, h))
        if (tuple(target), tuple(T)) not in seen:
            return move, target, next_seed, T
    raise RuntimeError("no new feasible neighbour found in 256 proposals")


def emit(row):
    print(json.dumps(row, sort_keys=True, separators=(",", ":")), flush=True)


def search(M, restart, budget):
    search_seed = 530_000_000 + 1000 * M + restart
    rng = random.Random(search_seed)
    family, target = targets(M)[restart]
    seed = rng.getrandbits(32)
    emit(dict(event="start", M=M, restart=restart, family=family, budget=budget,
              search_seed=search_seed, score_order=SCORE))
    best = current_score = None
    current, current_seed = target, seed
    seen, moves = set(), Counter()
    totals = {stage: Counter() for stage in STAGES}
    maxima = {stage: Counter() for stage in STAGES}
    hit_evaluations = 0
    move, preview = "start", None
    for step in range(1, budget + 1):
        T, metrics, hits, score = evaluate(M, target, seed)
        assert preview is None or T == preview
        state = (tuple(target), tuple(T))
        assert state not in seen
        seen.add(state)
        moves[move] += 1
        for stage, stats in metrics.items():
            for key in ("e", "maxdeg", "c4", "p4", "longest_cycle", "longest_path"):
                maxima[stage][key] = max(maxima[stage][key], stats[key])
            for key in ("c4", "p4", "odd", "wheels", "antiholes"):
                totals[stage][key] += stats[key]
            totals[stage]["with_odd"] += bool(stats["odd"])
        improved = best is None or score > best["score"]
        if improved or hits:
            row = dict(M=M, restart=restart, step=step, move=move, target=target,
                       chain_seed=seed, T=T, score=score, graphs=metrics)
            if improved:
                best = row
                emit(dict(row, event="improvement"))
            if hits:
                hit_evaluations += 1
                emit(dict(row, event="hit", certificates=hits))
        # A strict improvement or a tie always moves. An occasional downhill
        # move lets the walk leave the basin of its current high-scoring target.
        if current_score is None or score >= current_score or rng.randrange(8) == 0:
            current, current_seed, current_score = target, seed, score
        if step < budget:
            move, target, seed, preview = propose(M, current, current_seed, len(T), seen, rng)
    emit(dict(event="finish", M=M, restart=restart, evaluations=len(seen),
              moves=moves, hit_evaluations=hit_evaluations, totals=totals, maxima=maxima,
              best_step=best["step"], best_score=best["score"],
              best_target=best["target"], best_chain_seed=best["chain_seed"]))


def verify(path):
    """Replay all stored improvements and positive witnesses from target and seed."""
    checked = 0
    last_state = None
    for line in path.read_text().splitlines():
        row = json.loads(line)
        if row["event"] not in ("improvement", "hit"):
            continue
        state = row["M"], row["target"], row["chain_seed"]
        if state != last_state:
            T, metrics, hits, score = evaluate(*state)
            last_state = state
        assert (T, metrics, score) == (row["T"], row["graphs"], row["score"])
        if row["event"] == "hit":
            # JSON encodes the census's integer histogram keys as strings.
            assert hits and json.loads(json.dumps(hits)) == row["certificates"]
        checked += 1
    assert checked
    print(f"{path.name}: replayed {checked} improvement and hit records")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("M", choices=BUDGET, type=int, nargs="?")
    parser.add_argument("--restart", choices=range(3), type=int)
    parser.add_argument("--budget", type=int, help="evaluations per restart")
    parser.add_argument("--verify", type=Path, metavar="LOG")
    args = parser.parse_args()
    if args.verify is not None:
        if any(x is not None for x in (args.M, args.budget, args.restart)):
            parser.error("--verify takes only a JSONL log")
        verify(args.verify)
    else:
        if args.M is None or (args.budget is not None and args.budget < 1):
            parser.error("supply M and a positive evaluation budget")
        for restart in (range(3) if args.restart is None else (args.restart,)):
            search(args.M, restart, args.budget or BUDGET[args.M])


if __name__ == "__main__":
    main()

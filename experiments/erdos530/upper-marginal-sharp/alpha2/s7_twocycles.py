"""Certify and search the S7 split bound on two seven-cycles (S7twocycles.md)."""

import argparse
import math
import os
import random
import resource
import shlex
import subprocess
import sys
import tempfile
import time
from collections import Counter
from contextlib import contextmanager
from fractions import Fraction
from functools import reduce
from operator import or_
from pathlib import Path

if not __debug__:
    raise SystemExit("Run without -O so the verification assertions execute.")

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from alpha2_check import max_split
from s7_beyond import adjacency, bipartition, c5_control, cycle_edges, edges, odd_cycles
from s7_beyond import pivots, rule_from_orders, vertices
from s7_girth7 import bridge_example
from s7_graphs import pattern_orbits, run, run_chunk, split_sums
from s7search.search import Score, actual_value, insertion, neighbors, transposition


def graph_data(name):
    """B joins vertices 0 and 7. F identifies them and shifts 8,...,13 down by one."""
    adj, ordered = bridge_example()
    if name == "F":
        image = [*range(7), 0, *range(7, 13)]
        ordered = [tuple(sorted((image[u], image[v]))) for u, v in ordered if image[u] != image[v]]
        adj = adjacency(13, ordered)
    es = edges(adj)
    assert len(es) == len(ordered) == len(adj) + 1
    assert [len(c) for c, _ in odd_cycles(adj)] == [7, 7]
    return adj, tuple(es.index(e) for e in ordered)


def tables(adj, order):
    es = edges(adj)
    w = rule_from_orders(adj, [es[j] for j in order], range(len(adj)))
    return w, pivots(len(adj), w)


def replay(adj, order, shared):
    n = len(adj)
    num, bound = split_sums(n, *tables(adj, order), shared)
    return num, bound, 1 << (n - shared.bit_count())


@contextmanager
def scorer(binary, adj):
    """Keep the graph tables in one C process throughout a search."""
    args = [str(binary), "scores", str(len(adj)), *map(str, adj)]
    with subprocess.Popen(args, text=True, stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
        def score(order):
            proc.stdin.write(" ".join(map(str, order)) + "\n")
            proc.stdin.flush()
            line = proc.stdout.readline()
            if not line:
                raise RuntimeError(f"graph scorer stopped on {order}")
            return Score(*map(int, line.split()))

        try:
            yield score
        finally:
            proc.stdin.close()
        if proc.wait():
            raise RuntimeError("graph scorer failed")


def controls(binary):
    c5_control()
    for n, cycle_order, shared, expected, expected_bound in (
        (5, (0, 1, 2, 4, 3), 0, Fraction(17, 8), Fraction(9, 4)),
        (13, (0, 12, 1, 11, 3, 5, 4, 8, 6, 2, 10, 9, 7), 2**2 + 2**12, 2, 2),
    ):
        adj = adjacency(n, cycle_edges(n))
        es = edges(adj)
        order = tuple(es.index(tuple(sorted((j, (j + 1) % n)))) for j in cycle_order)
        num, bound, den = replay(adj, order, shared)
        assert (Fraction(num, den), Fraction(bound, den)) == (expected, expected_bound)
        assert actual_value(cycle_order, tuple(range(n)), shared) == (expected, expected_bound)
        with scorer(binary, adj) as score:
            assert Fraction(score(order).peak, 1 << n) == expected_bound
        print(f"C{n} published order: I={shared:#x} actual={num}/{den}={expected} "
              f"envelope={bound}/{den}={expected_bound}", flush=True)


def summarize(bounds):
    levels = sorted(set(bounds.values()), reverse=True)
    hits = [i for i, value in bounds.items() if value == levels[0]]
    return Score(levels[0], levels[1] if len(levels) > 1 else -1, len(hits), min(hits))


def explicit_order(binary):
    adj, order = graph_data("B")
    n = len(adj)
    w, pv = tables(adj, order)
    peak, shared, diff = max_split(n, pv)
    assert peak == 2
    print(f"B published order={order}, increasing vertex order")
    print(f"  all supports: {3**n} patterns, {4**n} oriented splits, maximum={peak}, "
          f"witness I={shared:#x} D={diff:#x}")
    # Independent all-intersection values on the full support, including the
    # nontrivial objective in which neither first-edge endpoint is shared.
    u, v = edges(adj)[order[0]]
    top = (1 << u) | (1 << v)
    off_top = {}
    actual_peak = (-1, 0)
    full_peak = -1
    for i in range(1 << n):
        num, bound = split_sums(n, w, pv, i)
        scaled = num << i.bit_count()
        full_peak = max(full_peak, scaled)
        if not i & top:
            off_top[i] = bound << i.bit_count()
            if scaled > actual_peak[0]:
                actual_peak = scaled, i
        else:
            assert (bound << i.bit_count()) <= 2 << n
    assert full_peak == 2 << n
    profile = summarize(off_top)
    with scorer(binary, adj) as score:
        assert score(order) == profile
    num, _ = split_sums(n, w, pv, actual_peak[1])
    den = 1 << (n - actual_peak[1].bit_count())
    print(f"  full support: {2**n} intersections, {3**n} splits, maximum=2; "
          f"off-top actual maximum={num}/{den}={Fraction(num, den)} at I={actual_peak[1]:#x}, "
          f"F={Fraction(profile.peak, 1 << n)}, F maximizers={profile.count}", flush=True)


def check_search_score(binary, name, adj):
    """Compare the search score with all oriented split sums on a shuffled rule."""
    n, es = len(adj), edges(adj)
    rng = random.Random(130714 + n)
    order = rng.sample(range(len(es)), len(es))
    vertex_order = rng.sample(range(n), n)
    data = " ".join(map(str, order + vertex_order)) + "\n"
    raw = list(map(int, run(binary, "evaluate", adj, data).split()))
    assert len(raw) == 2 << n
    w = rule_from_orders(adj, [es[j] for j in order], vertex_order)
    pv = pivots(n, w)
    top = sum(1 << v for v in es[order[0]])
    off_top = {}
    for i in range(1 << n):
        num, bound = split_sums(n, w, pv, i)
        assert (num, bound) == (raw[2 * i], raw[2 * i + 1])
        if not i & top:
            off_top[i] = bound << i.bit_count()
    profile = summarize(off_top)
    with scorer(binary, adj) as score:
        assert score(order) == profile
    print(f"{name} shuffled rule: Python and C agree on {1 << n} raw actual and envelope sums, "
          f"F={Fraction(profile.peak, 1 << n)}, runner-up, multiplicity and witness", flush=True)


def census(binary, name, adj):
    n, m = len(adj), len(edges(adj))
    reps, automorphisms, edge_actions = pattern_orbits(adj)
    # Large intersections include simple equalities, giving a lower bound early.
    reps.sort(key=lambda pair: -pair[0].bit_count())
    record = run_chunk(binary, adj, reps, None, None)
    assert int(record["denom"]) == 1 << n
    order = tuple(map(int, record["order"].split(",")))
    assert sorted(order) == list(range(m))
    i = int(record["I"])
    assert all(not (i >> v) & 1 for v in edges(adj)[order[0]])
    num, bound, den = replay(adj, order, i)
    assert (bound << i.bit_count()) == int(record["scaled"])
    assert num == bound == 2 * den
    print(f"{name} exhaustive: {automorphisms} automorphisms, {edge_actions} edge actions, "
          f"{m * 2**(n-2)} labelled (I, first edge) pairs, {len(reps)} orbits")
    print(f"  {math.factorial(m)} labelled edge orders, {record['tails']} tails across orbits, "
          f"{record['nodes']} prefix nodes, max F=2, cpu_s={record['cpu']}")
    print(f"  I={i:#x}, order={order}, increasing vertices: actual={num}/{den}, "
          f"envelope={bound}/{den}", flush=True)


def check_large_prefix(name, adj):
    """Check the forest-rank and remote-edge estimates whenever the stopped J is B or F."""
    n = len(adj)
    full = (1 << n) - 1
    es = edges(adj)
    masks = [(1 << a) | (1 << b) for a, b in es]
    cycles = [mask for _, mask in odd_cycles(adj)]
    prefixes = stars = 0
    for subset in range(1, 1 << len(es)):
        indices = list(vertices(subset))
        early = [masks[j] for j in indices]
        u = reduce(or_, early)
        if any(c & u == c for c in cycles) or not any(u | e == full for e in masks):
            continue
        early_adj = adjacency(n, [es[j] for j in indices])
        _, components = bipartition(early_adj, u)
        rank = u.bit_count() - components
        assert u.bit_count() >= 11 and rank >= 6
        prefixes += 1
        for v in vertices(u):
            star = (1 << v) | early_adj[v]
            for e in early:
                if e & (1 << v) or (e & star).bit_count() != 1:
                    continue
                forced = star | e
                assert rank >= forced.bit_count() + 2
                assert any(h & forced == 0 for h in early)
                stars += 1
    assert prefixes and stars
    print(f"{name} as stopped J: {prefixes} possible preceding edge sets, "
          f"{stars} connected-star estimates checked", flush=True)


def tight_start(adj, rng):
    """Place one incident flank at each end of the top edge, as in S7search.md."""
    es = edges(adj)
    top = rng.randrange(len(es))
    a, b = es[top]
    flanks = [rng.choice([j for j, e in enumerate(es) if j != top and v in e]) for v in (a, b)]
    rng.shuffle(flanks)
    first = (top, *flanks)
    tail = [j for j in range(len(es)) if j not in first]
    return (*first, *rng.sample(tail, len(tail)))


def cpu_time():
    child = resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.process_time() + child.ru_utime + child.ru_stime


def search(binary, name, adj, published, restarts, steps, seed, list_attainers):
    n, m = len(adj), len(edges(adj))
    scale = 1 << n
    rng = random.Random(seed)
    cache = {}
    terminals = Counter()
    start = cpu_time()
    print(f"{name}: lexicographic edge labels={edges(adj)}")
    print(f"  seed={seed}, restarts={restarts}, stochastic steps={steps}, all list positions mutable")
    with scorer(binary, adj) as evaluate:
        def score(order):
            if order not in cache:
                result = cache[order] = evaluate(order)
                if result.peak > 2 * scale:
                    num, bound, den = replay(adj, order, result.witness)
                    raise AssertionError((name, order, result.witness, num, bound, den))
            return cache[order]

        for j in range(restarts):
            kind = ("published", "tight", "uniform")[j % 3]
            if kind == "published":
                order = published
            elif kind == "tight":
                order = tight_start(adj, rng)
                assert score(order).peak == 2 * scale
            else:
                order = tuple(rng.sample(range(m), m))
            tie = "multiplicity" if j % 2 else "runner"
            current = score(order)
            for step in range(steps):
                i, k = rng.sample(range(m), 2)
                move = rng.choice((insertion, transposition))
                trial = move(order, i, k)
                value = score(trial)
                if value.key(tie) >= current.key(tie) or (2 * step < steps and rng.randrange(8) == 0):
                    order, current = trial, value
            while True:
                options = neighbors(order, 0)
                rng.shuffle(options)
                trial = max(options, key=lambda o: score(o).key(tie))
                value = score(trial)
                if value.key(tie) <= current.key(tie):
                    break
                order, current = trial, value
            num, bound, den = replay(adj, order, current.witness)
            assert (bound << current.witness.bit_count()) == current.peak
            peak, actual = Fraction(bound, den), Fraction(num, den)
            terminals[peak, actual] += 1
            print(f"  restart={j+1:02d} start={kind} tie={tie} F={peak} "
                  f"next={Fraction(current.runner, scale)} multiplicity={current.count} "
                  f"I={current.witness:#x} actual={num}/{den} order={','.join(map(str, order))}",
                  flush=True)
    best = max(s.peak for s in cache.values())
    print(f"{name} search: restarts={restarts}, distinct lists={len(cache)}, "
          f"largest F={Fraction(best, scale)}, lists at largest F={sum(s.peak == best for s in cache.values())}, "
          f"cpu_s={cpu_time()-start:.3f}")
    print("  terminals (F, actual with increasing vertices, count): "
          + ", ".join(f"({p}, {a}, {k})" for (p, a), k in sorted(terminals.items())), flush=True)
    if list_attainers:
        for order, value in cache.items():
            if value.peak == 2 * scale:
                print(f"{name} F=2 I={value.witness:#x} order={','.join(map(str, order))}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("all", "check", "search"), default="all", nargs="?")
    parser.add_argument("--restarts", type=int, default=96, help="hill-climb restarts per graph")
    parser.add_argument("--steps", type=int, default=64, help="random proposals before strict ascent")
    parser.add_argument("--seed", type=int, default=5300714)
    parser.add_argument("--list-attainers", action="store_true",
                        help="print every tested list with F=2 and a maximizing intersection")
    args = parser.parse_args()
    if args.restarts < 3 or args.steps < 0:
        parser.error("require at least three restarts and nonnegative steps")
    with tempfile.TemporaryDirectory(prefix="s7-twocycles-") as tmp:
        binary = Path(tmp) / "s7_graphs"
        subprocess.run([*shlex.split(os.environ.get("CC", "cc")), "-std=c11", "-O3", "-march=native",
                        "-Wall", "-Wextra", "-Werror", str(HERE / "s7_graphs.c"), "-o", str(binary)],
                       check=True)
        controls(binary)
        if args.mode != "search":
            explicit_order(binary)
        for j, name in enumerate(("B", "F")):
            adj, published = graph_data(name)
            if args.mode != "search":
                census(binary, name, adj)
                check_search_score(binary, name, adj)
                check_large_prefix(name, adj)
            if args.mode != "check":
                search(binary, name, adj, published, args.restarts, args.steps,
                       args.seed + j, args.list_attainers)
    print("All checks passed.", flush=True)


if __name__ == "__main__":
    main()

"""Count ten-vertex C7 stopping graphs and check their edge-order prefixes for S7."""

import argparse
import itertools
import math
import random
import subprocess
import sys
import time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from s7_beyond import adjacency, cycle_edges, odd_cycles, odd_girth
from s7_graphs import graph6, graphs_by_size
from s7_prefix9 import PackedTable, can_stop, continuation, controls, evaluate, inventory, run
from s7_prefix9 import catalogue as nine_catalogue
from s7_prefix_extension import Extension, PrefixSearch, best_tail_by_loss


def markings(adj, cycle):
    """Encode the three cycle neighbourhoods and the three edges among their owners."""
    outside = sorted(set(range(10)) - set(cycle))
    for start in range(7):
        for step in (1, -1):
            order = [cycle[(start + step * i) % 7] for i in range(7)]
            neighbours = {v: sum(((adj[v] >> u) & 1) << i for i, u in enumerate(order))
                          for v in outside}
            for a, b, c in itertools.permutations(outside):
                links = (adj[a] >> b & 1) | ((adj[a] >> c & 1) << 1) | ((adj[b] >> c & 1) << 2)
                yield neighbours[a], neighbours[b], neighbours[c], links


def unmarked_key(adj, cycles):
    return min(key for cycle, _ in cycles if len(cycle) == 7 for key in markings(adj, cycle))


def attachment_recount():
    """Count labelled encodings on a fixed C7, including each possible marked cycle."""
    base = cycle_edges(7)
    allowed = [m for m in range(128)
               if all(not (m & ((m << d) | (m >> (7 - d)))) for d in (1, 3))]
    seen, labelled, ncycles = set(), Counter(), {}
    for a, b, c in itertools.product(allowed, repeat=3):
        incident = [(u, v) for v, nb in enumerate((a, b, c), 7) for u in range(7) if nb >> u & 1]
        for links in range(8):
            if (a, b, c, links) in seen:
                continue
            extra = [e for j, e in enumerate(((7, 8), (7, 9), (8, 9))) if links >> j & 1]
            pairs = base + incident + extra
            adj = adjacency(10, pairs)
            orbit = set(markings(adj, range(7)))
            assert seen.isdisjoint(orbit)
            seen.update(orbit)
            cycles = odd_cycles(adj)
            if len(cycles[0][0]) < 7 or not can_stop(adj, pairs, [mask for _, mask in cycles]):
                continue
            key = unmarked_key(adj, cycles)
            count = sum(len(cycle) == 7 for cycle, _ in cycles)
            assert ncycles.setdefault(key, count) == count
            labelled[key] += len(orbit)
    assert len(seen) == 8 * len(allowed) ** 3
    # A labelled encoding has |Aut(J)| preimages among the 14 * 3! * #C7 markings.
    groups = {}
    for key, count in labelled.items():
        groups[key], remainder = divmod(14 * math.factorial(3) * ncycles[key], count)
        assert remainder == 0
    return groups, len(seen)


def catalogue():
    graphs = graphs_by_size(10)[10]
    seven = [adj for adj in graphs if odd_girth(adj) == 7]
    # Here a positive count of ordered prefixes decides membership. The marked
    # cycle generation instead uses the bipartite, isolate-free complement test.
    entries = (inventory(adj) for adj in seven)
    stopping = sorted((e for e in entries if e.prefixes), key=lambda e: (e.prefixes, graph6(e.search.adj)))
    return stopping, len(graphs), len(seven)


def census(entries, total, seven):
    marked, encodings = attachment_recount()
    generated = {}
    for entry in entries:
        adj = entry.search.adj
        key = unmarked_key(adj, odd_cycles(adj))
        assert key not in generated
        generated[key] = len(entry.search.actions)
    assert generated == marked
    print(f"Among {total} non-bipartite graphs of odd girth >= 7, {seven} have odd girth 7 "
          f"and {len(entries)} qualify as stopping graphs.")
    print(f"The marked C7 recount covers {encodings} labelled attachments after the distance filter. "
          f"All {len(marked)} unmarked types and automorphism orders agree.")


def pilot(entry, number, samples):
    search = entry.search
    packed = PackedTable(search)
    rng = random.Random(5301000 + number)
    start = time.process_time()
    refined = failed = 0
    for _ in range(samples):
        order, added = entry.sample(rng)
        used, failures = evaluate(search, order, added, packed)
        refined += used
        for shared, numerator in failures:
            denominator = 1 << (search.full ^ shared).bit_count()
            actual = continuation(search, order, shared)
            assert actual <= numerator
            print(f"   candidate prefix={order} i={shared} bound={numerator}/{denominator} "
                  f"direct={actual}/{denominator}")
        failed += len(failures)
    elapsed = time.process_time() - start
    projected = elapsed * entry.prefixes / samples
    print(f"   sampled={samples} refined={refined} failed={failed} CPU_s={elapsed:.4f} "
          f"projected_s={projected:.3f}", flush=True)
    return projected


def native(binary, mode, search, queries=()):
    graph = [f"{len(search.adj)} {len(search.pairs)} {len(search.actions)}"]
    graph.extend(f"{u} {v}" for u, v in search.pairs)
    graph.extend(" ".join(map(str, a)) for a in search.actions)
    graph.append("".join("1" if odd else "0" for odd in search.nonbip))
    graph.extend(" ".join(map(str, (len(order), shared, *order))) for order, shared in queries)
    result = subprocess.run([binary, mode], input="\n".join(graph) + "\n",
                            stdout=subprocess.PIPE, text=True, check=True)
    return result.stdout.splitlines()


def native_check(entry, binary):
    search = entry.search
    *witnesses, counts = native(binary, "check", search)
    name, labelled, prefixes, pairs, refined, failed, visits, cpu = counts.split()
    assert name == "counts" and (int(labelled), int(prefixes), int(pairs)) == (
        entry.orders, entry.prefixes, entry.patterns)
    assert len(witnesses) == int(failed)
    violations = 0
    lines = []
    for witness in witnesses:
        name, *values = witness.split()
        assert name == "candidate"
        shared, num, *order = map(int, values)
        ext = Extension(search.adj, [search.pairs[j] for j in order], search.full, search.has_edge)
        den = 1 << (search.full ^ shared).bit_count()
        actual = continuation(search, order, shared)
        assert ext.bound(shared, tail_solver=best_tail_by_loss)[0] == num and actual <= num
        violations += actual > 2 * den
        lines.append(f"   witness prefix={order} i={shared} bound={num}/{den} direct={actual}/{den}")
    lines.append(f"   exhausted={prefixes} refined={refined} failed={failed} direct_violations={violations} "
                 f"CPU_s={cpu} tree_visits={visits}")
    return lines


def compare_log(entries, filename, binary):
    recorded = {}
    path = Path(__file__).resolve().parent / "logs" / filename
    for line in path.read_text().splitlines():
        if " attachments=" in line:
            graph = line.split()[1]
            totals = tuple(int(field.split("=")[1]) for field in line.split()[-3:])
        elif " exhausted=" in line:
            fields = dict(field.split("=") for field in line.split())
            assert graph not in recorded and int(fields["exhausted"]) == totals[1]
            recorded[graph] = (*totals, int(fields["refined"]), int(fields["failed"]))
    matched = refinements = 0
    for entry in entries:
        graph = graph6(entry.search.adj)
        if graph in recorded:
            counts, = native(binary, "check", entry.search)
            name, *values = counts.split()
            assert name == "counts" and tuple(map(int, values[:5])) == recorded[graph]
            matched += 1
            refinements += recorded[graph][3]
    print(f"{matched} complete rows match {filename}, including {refinements} terminal refinements.")
    return matched


def compare(entries, samples, binary):
    c5 = PrefixSearch(adjacency(5, cycle_edges(5)))
    order = tuple(c5.pairs.index(e) for e in [(0, 1), (1, 2), (2, 3), (0, 4)])
    got = native(binary, "probe", c5, [(order, 0), (order, 16)])
    assert [int(line.split()[1]) for line in got] == [70, 34]
    assert [continuation(c5, order, i) for i in (0, 16)] == [68, 34]
    print("C5 gives refined 70/32 and direct 68/32. With vertex 4 shared both give 34/16.")
    table = PackedTable(c5)
    expected_witnesses = set()
    for prefix, added, _ in c5.orbits():
        _, failures = evaluate(c5, prefix, added, table, crosscheck=True)
        expected_witnesses.update((i, num, *prefix) for i, num in failures)
    *witnesses, counts = native(binary, "check", c5)
    assert {tuple(map(int, line.split()[1:])) for line in witnesses} == expected_witnesses
    assert int(counts.split()[5]) == len(expected_witnesses) > 0
    direct_violations = 0
    for i, num, *prefix in expected_witnesses:
        actual = continuation(c5, prefix, i)
        assert actual <= num
        direct_violations += actual > 2 << (c5.full ^ i).bit_count()
    print(f"The complete C5 control reproduces all {len(witnesses)} candidates, "
          f"with {direct_violations} direct continuations above two.")

    assert compare_log(nine_catalogue(), "s7_prefix9_all.log", binary) == 18
    matched = compare_log((entry for _, entry in entries), "s7_prefix10_unpruned.log", binary)
    if len(entries) == 112:
        assert matched == 30
    final_pairs = partial_pairs = refined = 0
    for n, entry in entries:
        search = entry.search
        packed = PackedTable(search)
        rng = random.Random(5301000 + n)
        queries, expected, partial, expected_partial = [], [], [], []
        for k in range(samples):
            order, added = entry.sample(rng)
            ext = None
            for i, coarse in packed.bounds(order, added):
                upper = coarse
                if coarse > 2 << (search.full ^ i).bit_count():
                    if ext is None:
                        ext = Extension(search.adj, [search.pairs[j] for j in order],
                                        search.full, search.has_edge)
                    upper = ext.bound(i, tail_solver=best_tail_by_loss)[0]
                    refined += 1
                queries.append((order, i))
                expected.append((coarse, upper))
            prefix = order[:1 + k % (len(order) - 1)]
            zero = next(packed.bounds(prefix, 0))[1]
            for i, coarse in packed.bounds(prefix, added):
                assert coarse << i.bit_count() == zero
                partial.append((prefix, i))
                expected_partial.append(coarse)
        assert [tuple(map(int, s.split())) for s in native(binary, "probe", search, queries)] == expected
        assert list(map(int, native(binary, "table", search, partial))) == expected_partial
        final_pairs += len(queries)
        partial_pairs += len(partial)
    print(f"Agreement on {len(entries) * samples} sampled prefixes, {final_pairs} terminal numerators, "
          f"{refined} exact projected-tail values and {partial_pairs} proper-prefix numerators.")


def description(n, entry):
    search = entry.search
    key = unmarked_key(search.adj, odd_cycles(search.adj))
    return (f"{n:3d} {graph6(search.adj)} attachments={key} edges={len(search.pairs)} "
            f"aut={len(search.actions)} labelled={entry.orders} orbits={entry.prefixes} "
            f"pairs={entry.patterns}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("census", "pilot", "check", "controls", "compare"))
    parser.add_argument("--binary", type=Path, help="compiled s7_prefix10.cpp for check or compare")
    parser.add_argument("--jobs", type=int, default=1, help="parallel graphs in a binary check")
    parser.add_argument("--pilot-order", type=Path, help="schedule a binary check by this pilot log")
    parser.add_argument("--types", type=int, nargs="+", help="census indices, in run order")
    parser.add_argument("--samples", type=int, help="prefixes per type (pilot: 500; controls: 16)")
    args = parser.parse_args()
    if args.samples is not None and args.samples < 1:
        parser.error("--samples must be positive")
    if args.jobs < 1 or ((args.jobs != 1 or args.pilot_order) and
                         (args.mode != "check" or not args.binary)):
        parser.error("parallel or pilot-ordered runs require check --binary and positive --jobs")
    entries, total, seven = catalogue()
    numbers = args.types or list(range(1, len(entries) + 1))
    if any(n < 1 or n > len(entries) for n in numbers) or len(set(numbers)) != len(numbers):
        parser.error("unknown or repeated type index")
    if args.mode == "census":
        census(entries, total, seven)
    if args.mode == "controls":
        controls([entries[n - 1] for n in numbers], args.samples or 16)
        return
    if args.binary:
        args.binary = args.binary.resolve()
    if args.mode == "compare":
        if not args.binary:
            parser.error("compare requires --binary")
        compare([(n, entries[n - 1]) for n in numbers], args.samples or 500, args.binary)
        return
    if args.mode == "check" and args.binary:
        if args.pilot_order:
            costs = {}
            for line in args.pilot_order.read_text().splitlines():
                if " attachments=" in line:
                    n = int(line.split()[0])
                elif " projected_s=" in line:
                    costs[n] = float(line.split(" projected_s=")[1])
            if not set(numbers) <= costs.keys():
                parser.error("the pilot must contain a projection for every selected type")
            numbers.sort(key=costs.get)
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            results = pool.map(lambda n: native_check(entries[n - 1], args.binary), numbers)
            for n, lines in zip(numbers, results):
                print(description(n, entries[n - 1]), *lines, sep="\n", flush=True)
        return
    projected = 0
    for n in numbers:
        entry = entries[n - 1]
        search = entry.search
        print(description(n, entry), flush=True)
        if args.mode == "pilot":
            projected += pilot(entry, n, args.samples or 500)
        elif args.mode == "check":
            run(entry, PackedTable(search))
    if args.mode == "pilot":
        print(f"Total projected CPU hours: {projected / 3600:.3f}.")
    if args.mode == "census":
        print(f"Totals: labelled={sum(e.orders for e in entries)} "
              f"orbits={sum(e.prefixes for e in entries)} pairs={sum(e.patterns for e in entries)}")


if __name__ == "__main__":
    main()

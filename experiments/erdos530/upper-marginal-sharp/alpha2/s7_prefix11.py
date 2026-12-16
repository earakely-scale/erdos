"""Eleven-vertex stopping graphs containing a seven-cycle in the S7 prefix test."""

import argparse
import csv
import hashlib
import itertools
import json
import math
import random
import subprocess
import sys
import tempfile
import time
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from s7_beyond import adjacency, cycle_edges, odd_cycles, odd_girth
from s7_graphs import canon, graph6, graphs_by_size
from s7_prefix9 import PackedTable, can_stop, continuation, evaluate, inventory
from s7_prefix10 import compare_log, native
from s7_prefix_extension import Extension, PrefixSearch, best_tail_by_loss, bits, submasks
from graphs import from_graph6


def marked_census():
    """Orbit sizes of the labelled attachments to a fixed cycle, then forget the cycle."""
    allowed = [mask for mask in range(128)
               if all(not (mask & ((mask << d) | (mask >> (7 - d)))) for d in (1, 3))]
    assert len(allowed) == 15
    dihedral = [{mask: sum(((mask >> ((start + step * j) % 7)) & 1) << j for j in range(7))
                 for mask in allowed} for start in range(7) for step in (1, -1)]
    links = list(itertools.combinations(range(4), 2))
    relabel = {}
    for p in itertools.permutations(range(4)):
        positions = [links.index(tuple(sorted((p[a], p[b])))) for a, b in links]
        relabel[p] = [sum(((mask >> old) & 1) << new for new, old in enumerate(positions))
                      for mask in range(64)]
    labelled = Counter()
    cycles_per_graph = {}
    total = 0
    for neighbours in itertools.combinations_with_replacement(allowed, 4):
        images = [tuple(action[mask] for mask in neighbours) for action in dihedral]
        if min(tuple(sorted(image)) for image in images) != neighbours:
            continue
        stabilizer = [table for image in images for p, table in relabel.items()
                      if tuple(image[i] for i in p) == neighbours]
        incident = [(v, u) for u, mask in enumerate(neighbours, 7) for v in range(7)
                    if mask >> v & 1]
        for mask in range(64):
            if any(table[mask] < mask for table in stabilizer):
                continue
            fixed = sum(table[mask] == mask for table in stabilizer)
            orbit, remainder = divmod(14 * 24, fixed)
            assert remainder == 0
            total += orbit
            outside = [(7 + a, 7 + b) for j, (a, b) in enumerate(links) if mask >> j & 1]
            pairs = cycle_edges(7) + incident + outside
            adj = adjacency(11, pairs)
            cycles = odd_cycles(adj)
            if len(cycles[0][0]) != 7 or not can_stop(adj, pairs, [c for _, c in cycles]):
                continue
            key = graph6(canon(adj))
            count = sum(len(c) == 7 for c, _ in cycles)
            assert cycles_per_graph.setdefault(key, count) == count
            labelled[key] += orbit
    assert total == len(allowed) ** 4 * 64
    groups = {}
    for key, count in labelled.items():
        groups[key], remainder = divmod(14 * 24 * cycles_per_graph[key], count)
        assert remainder == 0
    return total, groups


def census():
    graphs = graphs_by_size(11)[11]
    rows = []
    seven = 0
    for adj in graphs:
        if odd_girth(adj) != 7:
            continue
        seven += 1
        entry = inventory(adj)
        if entry.prefixes:
            rows.append((graph6(adj), len(entry.search.pairs), len(entry.search.actions),
                         entry.orders, entry.prefixes, entry.patterns))
    total, groups = marked_census()
    assert len(rows) == len(groups) and {r[0]: r[2] for r in rows} == groups
    print(f"# nonbipartite={len(graphs)} girth7={seven} stopping={len(rows)} "
          f"labelled_attachments={total} type_and_group_comparison=pass")
    writer = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
    writer.writerow(("type", "graph6", "edges", "aut", "orders", "orbits", "pairs"))
    for number, row in enumerate(sorted(rows, key=lambda r: (r[4], r[0])), 1):
        writer.writerow((number, *row))


def table(path):
    with path.open() as source:
        return list(csv.DictReader((line for line in source if not line.startswith("#")),
                                   delimiter="\t"))


def independent_reward(candidates, weights):
    """Let each unresolved input choose its best eligible edge or singleton."""
    return sum(max((sum(count for bit, count in counts.items() if bit & candidate)
                    for candidate in candidates if candidate & subset == candidate), default=0)
               for subset, counts in weights.items())


def controls(binary):
    control = inventory(adjacency(5, cycle_edges(5)))
    c5 = control.search
    order = tuple(c5.pairs.index(e) for e in [(0, 1), (1, 2), (2, 3), (0, 4)])
    answer, = native(binary, "probe", c5, [(order, 0)])
    assert int(answer.split()[1]) == 70 and continuation(c5, order, 0) == 68
    print("C5 refined=70/32 direct=68/32")
    row = dict(type="C5", graph6=graph6(c5.adj), orders=str(control.orders),
               orbits=str(control.prefixes), pairs=str(control.patterns))
    for mode in ("first", "memo", "projected"):
        try:
            run_native(binary, mode, row, c5)
        except SystemExit as error:
            assert str(error).startswith("candidate type=C5 ")
            print(f"C5 {mode} early exit verified", error)
        else:
            raise AssertionError("the five-cycle has a failing prefix")
    for n, extra in [(5, []), (7, [(5, 6)]), (7, [(0, 5), (5, 6)])]:
        search = PrefixSearch(adjacency(n, cycle_edges(5) + extra))
        plain = native(binary, "check", search)
        projected = native(binary, "projected-all", search)
        assert plain[:-1] == projected[:-1]
        assert plain[-1].split()[1:4] == projected[-1].split()[1:4]
        failed = int(projected[-1].split()[5])
        assert failed == len(projected) - 1
        print(f"{graph6(search.adj)} all {failed} candidate records match, "
              f"proper_nodes={projected[-1].split()[8]}")
    search = PrefixSearch(from_graph6("J????CDAfw?"))
    order = (5, 7, 4, 0, 2, 1, 10, 3, 9)
    edges = [search.pairs[j] for j in order]
    support = sum(1 << v for v in {v for edge in edges[:7] for v in edge})
    early = Extension(search.adj, edges[:7], support, search.has_edge)
    finish = Extension(search.adj, edges, search.full, search.has_edge)
    scale = 1 << (search.full ^ support).bit_count()
    assert support == 1975 and early.bound(0, table_only=True)[0] == 1064
    assert native(binary, "table", search, [(order[:7], 0)]) == [str(1064 * scale)]
    assert early.bound(0, tail_solver=independent_reward)[0] == 962
    assert native(binary, "prefix-bound", search, [(order[:7], 0)]) == ["962"]
    assert finish.bound(64, table_only=True)[0] == 2102
    assert finish.bound(64, tail_solver=best_tail_by_loss)[0] == 1912
    assert native(binary, "probe", search, [(order, 64)]) == ["2102 1912"]
    print("type 5 proper coarse=1064/512 projected=962/512, terminal coarse=2102/1024 refined=1912/1024")
    path = HERE / "logs/s7_prefix10_all.log"
    # Representatives with zero and positive terminal-refinement counts.
    names = [line.split()[1] for line in path.read_text().splitlines()
             if " attachments=" in line][:10]
    entries = [inventory(from_graph6(name)) for name in names]
    assert compare_log(entries, path.name, binary) == len(names)
    for seed, (name, entry) in enumerate(zip(names, entries), 5301000):
        counts, = native(binary, "check", entry.search)
        row = dict(type="control", graph6=name, orders=str(entry.orders),
                   orbits=str(entry.prefixes), pairs=str(entry.patterns))
        mode, cached = run_native(binary, "memo", row, entry.search)
        assert mode == "counts" and cached[:6] == counts.split()[1:7]
        mode, fields = run_native(binary, "pilot", row, entry.search, seed, 500)
        timing = fields[3:]
        assert mode == "pilot"
        print(name, counts, f"memo_s={cached[6]}", f"pilot_s={timing[1]}", f"se_s={timing[2]}")


def check_entry(row, entry):
    assert (len(entry.search.actions), entry.orders, entry.prefixes, entry.patterns) == tuple(
        int(row[key]) for key in ("aut", "orders", "orbits", "pairs"))


def crosscheck(rows, samples, binary):
    """Check complete and proper-prefix native sums against the independent packed table."""
    for row in rows:
        entry = inventory(from_graph6(row["graph6"]))
        check_entry(row, entry)
        search = entry.search
        packed = PackedTable(search)
        rng = random.Random(5301300 + int(row["type"]))
        final_queries, final_values, partial_queries, partial_values = [], [], [], []
        refined = 0
        for _ in range(samples):
            order, added = entry.sample(rng)
            prefix = order[:rng.randrange(1, len(order))]
            for shared, coarse in packed.bounds(prefix, added):
                partial_queries.append((prefix, shared))
                partial_values.append(str(coarse))
            for shared, coarse in packed.bounds(order, added):
                bound = coarse
                if coarse > 2 << (search.full ^ shared).bit_count():
                    extension = Extension(search.adj, [search.pairs[j] for j in order],
                                          search.full, search.has_edge)
                    bound = extension.bound(shared, tail_solver=best_tail_by_loss)[0]
                    refined += 1
                final_queries.append((order, shared))
                final_values.append(f"{coarse} {bound}")
                if bound > 2 << (search.full ^ shared).bit_count():
                    raise SystemExit(f"candidate graph6={row['graph6']} prefix={order} "
                                     f"shared={shared} numerator={bound}")
        assert native(binary, "table", search, partial_queries) == partial_values
        assert native(binary, "probe", search, final_queries) == final_values
        print(row["type"], row["graph6"], f"sampled={samples}", f"final={len(final_values)}",
              f"proper={len(partial_values)}", f"refined={refined}", "agree", flush=True)


def compare_projection(rows, samples, binary):
    def full_tail(extension, shared, coarse):
        # The accepted threshold checker can return a passing coarse value. For
        # the numerical comparison with a smaller proper bound, optimize it too.
        fixed = inactive = forced = 0
        weights = {}
        w, pv = extension.winner, extension.pv
        for subset in submasks(extension.support ^ shared):
            x, y = subset | shared, extension.support ^ subset
            if w[x] and w[y]:
                fixed += (pv[x] & pv[y]).bit_count()
            elif not w[x] and not w[y]:
                inactive += 1
            elif w[x]:
                for v in bits(pv[x]):
                    t = y | v
                    if w[t]:
                        forced += bool(w[t] & v)
                    else:
                        weights.setdefault(t, Counter())[v] += 1
        reward = best_tail_by_loss(extension.candidates, weights)
        return min(coarse, fixed + 4 * inactive + 2 * (forced + reward))

    for row in rows:
        entry = inventory(from_graph6(row["graph6"]))
        check_entry(row, entry)
        search = entry.search
        packed = PackedTable(search)
        rng = random.Random(5301400 + int(row["type"]))
        queries, expected = [], []
        pairs = certified = above = 0
        for _ in range(samples):
            order, added = entry.sample(rng)
            prefix = order[:rng.randrange(1, len(order))]
            edges = [search.pairs[j] for j in prefix]
            support = sum(1 << v for v in {v for edge in edges for v in edge})
            local = Extension(search.adj, edges, support, search.has_edge)
            upper = local.bound(0, tail_solver=independent_reward)[0]
            denominator = 1 << support.bit_count()
            queries.append((prefix, 0))
            expected.append(str(upper))
            certified += upper <= 2 * denominator
            for shared, coarse in packed.bounds(order, added):
                den = 1 << (search.full ^ shared).bit_count()
                terminal = coarse
                if coarse > 2 * den or terminal * denominator > upper * den:
                    finish = Extension(search.adj, [search.pairs[j] for j in order],
                                       search.full, search.has_edge)
                    terminal = full_tail(finish, shared, coarse)
                    if coarse > 2 * den:
                        assert terminal == finish.bound(shared, tail_solver=best_tail_by_loss)[0]
                        above += upper <= 2 * denominator
                assert terminal * denominator <= upper * den
                pairs += 1
        assert native(binary, "prefix-bound", search, queries) == expected
        print(row["type"], row["graph6"], f"prefixes={samples}", f"certified={certified}",
              f"descendant_pairs={pairs}", f"coarse_above_below_certificate={above}", "agree", flush=True)


def run_native(binary, mode, row, search, *args):
    lines = [f"{len(search.adj)} {len(search.pairs)} {len(search.actions)}"]
    lines.extend(f"{u} {v}" for u, v in search.pairs)
    lines.extend(" ".join(map(str, action)) for action in search.actions)
    lines.append("".join("1" if odd else "0" for odd in search.nonbip))
    result = subprocess.run([binary, mode, *map(str, args)], input="\n".join(lines) + "\n",
                            stdout=subprocess.PIPE, text=True)
    if result.returncode == 3:
        name, shared, num, *order = result.stdout.split()
        assert name == "candidate"
        shared, num, order = int(shared), int(num), tuple(map(int, order))
        den = 1 << (search.full ^ shared).bit_count()
        support = 0
        for j in order[:-1]:
            support |= search.edge_masks[j]
        used, failures = evaluate(search, order, search.full ^ support, PackedTable(search))
        assert used and (shared, num) in failures
        actual = continuation(search, order, shared)
        raise SystemExit(f"candidate type={row['type']} graph6={row['graph6']} "
                         f"prefix={order} shared={shared} bound={num}/{den} "
                         f"direct={actual}/{den}")
    result.check_returncode()
    name, *fields = result.stdout.split()
    if mode not in ("root", "memo-root", "projected-root"):
        assert fields[:3] == [row[key] for key in ("orders", "orbits", "pairs")]
    return name, fields


def pilot(rows, samples, binary):
    print("type\tgraph6\tsamples\tpairs\trefined\tdirect_cpu_s\tdirect_projected_s"
          "\tsetup_s\tprojected_s\tse_s", flush=True)
    for row in rows:
        entry = inventory(from_graph6(row["graph6"]))
        check_entry(row, entry)
        packed = PackedTable(entry.search)
        rng = random.Random(5301100 + int(row["type"]))
        pairs = refined = 0
        start = time.process_time()
        for _ in range(samples):
            order, added = entry.sample(rng)
            used, failures = evaluate(entry.search, order, added, packed)
            if failures:
                shared, num = failures[0]
                den = 1 << (entry.search.full ^ shared).bit_count()
                actual = continuation(entry.search, order, shared)
                raise SystemExit(f"candidate type={row['type']} graph6={row['graph6']} "
                                 f"prefix={order} shared={shared} bound={num}/{den} "
                                 f"direct={actual}/{den}")
            pairs += 1 << added.bit_count()
            refined += used
        cpu = time.process_time() - start
        name, fields = run_native(binary, "pilot", row, entry.search,
                                  5301200 + int(row["type"]), samples)
        timing = fields[3:]
        assert name == "pilot" and len(timing) == 3
        print(row["type"], row["graph6"], samples, pairs, refined, f"{cpu:.6f}",
              f"{cpu * entry.prefixes / samples:.3f}", *timing, sep="\t", flush=True)


def sum_branches(parts, shared_first=False):
    totals = [sum(int(part[k]) for part in parts) for k in range(6)]
    if shared_first:
        # Each nonempty second-edge run visits its common first edge once.
        totals[5] -= max(0, sum(int(part[5]) > 0 for part in parts) - 1)
    extra = [str(sum(int(part[k]) for part in parts)) for k in range(7, len(parts[0]))]
    return [*map(str, totals), f"{sum(float(part[6]) for part in parts):.6f}", *extra]


def by_first_edge(binary, row, search, directory, split_first, mode):
    """Persist first-edge branches, optionally splitting a heavy one at its second edge."""
    directory.mkdir(parents=True, exist_ok=True)

    def children(prefix):
        stabilizer = [p for p in search.actions if all(p[i] == i for i in prefix)]
        return [j for j in range(len(search.pairs))
                if j not in prefix and all(p[j] >= j for p in stabilizer)]

    def branch(prefix):
        key = prefix[0] if len(prefix) == 1 else list(prefix)
        path = directory / ("-".join(map(str, prefix)) + ".json")
        if path.exists():
            graph, index, fields = json.loads(path.read_text())
            assert graph == row["graph6"] and index == key
        else:
            if prefix == (split_first,):
                fields = sum_branches([branch((*prefix, j)) for j in children(prefix)],
                                      shared_first=True)
            else:
                name, fields = run_native(binary, mode, row, search, *prefix)
                assert name == "counts"
            assert len(fields) == (9 if mode == "projected-root" else 7) and fields[4] == "0"
            with tempfile.NamedTemporaryFile(mode="w", dir=directory, delete=False) as out:
                json.dump([row["graph6"], key, fields], out)
                out.write("\n")
            Path(out.name).replace(path)
        assert len(fields) == (9 if mode == "projected-root" else 7) and fields[4] == "0"
        assert min(map(int, fields[:6])) >= 0
        return fields

    roots = children(())
    if split_first is not None and split_first not in roots:
        raise ValueError(f"{split_first} is not a canonical first edge of type {row['type']}")
    result = sum_branches([branch((j,)) for j in roots])
    assert result[:3] == [row[key] for key in ("orders", "orbits", "pairs")]
    return result


def exhaust(rows, binary, root_cache=None, split_first=None, traversal="plain"):
    print("type\tgraph6\torders\torbits\tpairs\trefined\tfailed\tvisits\tcpu_s\tupper_bound"
          "\ttraversal\tproper_nodes\tproper_pairs",
          flush=True)
    whole, root = {"plain": ("first", "root"), "memoized": ("memo", "memo-root"),
                   "projected": ("projected", "projected-root")}[traversal]
    if root_cache is not None:
        digest = hashlib.sha256(binary.read_bytes()).hexdigest()
        root_cache = root_cache / (digest if traversal == "plain" else digest + "-" + traversal)
    for row in rows:
        search = PrefixSearch(from_graph6(row["graph6"]))
        if root_cache is None:
            name, fields = run_native(binary, whole, row, search)
            assert name == "counts"
        else:
            fields = by_first_edge(binary, row, search, root_cache / row["type"], split_first,
                                   root)
        assert len(fields) == (9 if traversal == "projected" else 7) and fields[4] == "0"
        proper = fields[7:] if traversal == "projected" else ["0", "0"]
        assert int(proper[0]) <= int(fields[5]) and int(proper[1]) + int(fields[3]) <= int(fields[2])
        print(row["type"], row["graph6"], *fields[:7], 2, traversal, *proper, sep="\t", flush=True)


def report(rows, pilot_path, results_path):
    """Render the per-type evidence, checking the joins on type number and graph6."""
    def indexed(path):
        records = table(path)
        by_type = {r["type"]: r for r in records}
        assert len(by_type) == len(records)
        return by_type

    timings = indexed(pilot_path)
    results = indexed(results_path)
    assert set(timings) == {r["type"] for r in rows} and results.keys() <= timings.keys()
    rows.sort(key=lambda r: (float(timings[r["type"]]["projected_s"]), int(r["type"])))
    ranked = list(enumerate(rows, 1))
    for _, row in ranked:
        number = row["type"]
        timing = timings[number]
        assert timing["graph6"] == row["graph6"] and int(timing["samples"]) >= 500
        if number in results:
            result = results[number]
            assert all(result[k] == row[k] for k in ("graph6", "orders", "orbits", "pairs"))
            assert result["failed"] == "0" and result["upper_bound"] == "2"
            assert result["traversal"] in ("plain", "memoized", "projected")
            proper = int(result["proper_pairs"])
            assert 0 <= proper <= int(result["pairs"]) - int(result["refined"])
            assert 0 <= int(result["proper_nodes"]) <= int(result["visits"])
            assert result["traversal"] == "projected" or proper == int(result["proper_nodes"]) == 0
    direct = sum(float(r["direct_projected_s"]) for r in timings.values()) / 3600
    forecast = sum(float(r["projected_s"]) for r in timings.values()) / 3600
    se = math.sqrt(sum(float(r["se_s"]) ** 2 for r in timings.values())) / 3600
    samples = sum(int(r["samples"]) for r in timings.values())
    pairs = sum(int(r["pairs"]) for r in timings.values())
    refined = sum(int(r["refined"]) for r in timings.values())
    print(f"**[Computation]** The direct pilot checked {samples:,} sampled prefix orbits and "
          f"{pairs:,} intersections, including {refined:,} projected-tail refinements. "
          f"It projected {direct:,.1f} CPU-hours for direct enumeration. The pruned-tree pilot "
          f"projected {forecast:,.2f} CPU-hours for plain traversal across the census, with an estimated aggregate "
          f"standard error of {se:,.2f} hours from the separate type samples. "
          "[Per-type pilots](logs/s7_prefix11_pilot.tsv)\n")
    counts = [sum(int(r[k]) for r in results.values())
              for k in ("orbits", "pairs", "refined", "proper_pairs", "proper_nodes")]
    cpu = sum(float(r["cpu_s"]) for r in results.values())
    projected = sum(float(timings[number]["projected_s"]) for number in results)
    unfinished_edges = [int(row["edges"]) for row in rows if row["type"] not in results]
    cutoff = min(unfinished_edges) - 1 if unfinished_edges else max(int(r["edges"]) for r in rows)
    covered = sum(int(row["edges"]) <= cutoff for row in rows)
    edge_result = (f"This includes all {covered} stopping types with at most {cutoff} edges. "
                   if covered and unfinished_edges else "")
    coverage = (f"all {len(rows):,} stopping types" if len(results) == len(rows)
                else f"{len(results):,} of the {len(rows):,} stopping types")
    print(f"**[Exact computation]** The exhaustive checker certified the upper bound of two "
          f"for {coverage}. {edge_result}"
          f"The certified types cover {counts[0]:,} "
          f"prefix orbits and {counts[1]:,} intersections. The projected bound at "
          f"{counts[4]:,} proper prefixes certifies {counts[3]:,} of these pairs. "
          f"The three traversals together reached {counts[2]:,} terminal pairs whose coarse "
          f"numerator required refinement. "
          "[Exhaustive rows](logs/s7_prefix11_check.tsv)\n")
    modes = Counter(r["traversal"] for r in results.values())
    print(f"**[Computation]** The {modes['plain']:,} plain, {modes['memoized']:,} memoized "
          f"and {modes['projected']:,} projected-prefix checks took {cpu:,.1f} native CPU-seconds "
          f"in total. The pre-run pilot projected "
          f"{projected:,.1f} CPU-seconds for plain traversal of these types. All cost ranks and "
          "projections below use that pilot. [Measured times](logs/s7_prefix11_check.tsv)\n")

    for completed in (True, False):
        subset = [(rank, row) for rank, row in ranked if (row["type"] in results) == completed]
        if not subset:
            continue
        title = "Certified types" if completed else "Unfinished types with projected costs"
        print(f"<details>\n<summary>{title} ({len(subset):,})</summary>\n")
        print("| Cost rank | Type | graph6 | Edges | Aut | Projected CPU-s | SE (s) |", end="")
        print(" Pairs bounded | Proper-prefix pairs | Terminal refinements | CPU-s | Traversal |" if completed else "")
        print("| ---: | ---: | --- | ---: | ---: | ---: | ---: |", end="")
        print(" ---: | ---: | ---: | ---: | --- |" if completed else "")
        for rank, row in subset:
            timing = timings[row["type"]]
            # Encode punctuation so Markdown tables preserve literal graph6 characters.
            name = "".join(ch if ch.isalnum() or ch == "?" else f"&#{ord(ch)};"
                           for ch in row["graph6"])
            print(f"| {rank} | {row['type']} | <code>{name}</code> | {row['edges']} | "
                  f"{row['aut']} | {float(timing['projected_s']):,.3f} | "
                  f"{float(timing['se_s']):,.3f} |", end="")
            if completed:
                result = results[row["type"]]
                print(f" {int(result['pairs']):,} | {int(result['proper_pairs']):,} | {int(result['refined']):,} | "
                      f"{float(result['cpu_s']):,.3f} | {result['traversal']} |", end="")
            print()
        print("\n</details>\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("census", "controls", "compare", "compare-projection",
                                         "pilot", "check", "report"))
    parser.add_argument("--binary", type=Path)
    parser.add_argument("--census", type=Path, default=HERE / "logs/s7_prefix11_census.tsv")
    parser.add_argument("--pilot-order", type=Path)
    parser.add_argument("--results", type=Path, default=HERE / "logs/s7_prefix11_check.tsv")
    parser.add_argument("--root-cache", type=Path,
                        help="in check mode, resume each type by its canonical first edges")
    traversal = parser.add_mutually_exclusive_group()
    traversal.add_argument("--memoize", dest="traversal", action="store_const", const="memoized",
                           help="reuse subtrees with equal mixed-split pivot masks and coarse sum")
    traversal.add_argument("--projected-prefix", dest="traversal", action="store_const", const="projected",
                           help="also bound every continuation by projecting to an earlier endpoint set")
    parser.set_defaults(traversal="plain")
    parser.add_argument("--split-first", type=int, help="split this first edge by its second edge")
    parser.add_argument("--types", nargs="+", type=int)
    parser.add_argument("--shard", type=int, nargs=2, metavar=("I", "K"),
                        help="process rows I, I+K, ... in the selected order, starting at zero")
    parser.add_argument("--skip-done", nargs="+", type=Path,
                        help="skip completed rows in previous logs for the same mode")
    parser.add_argument("--samples", default=500, type=int)
    args = parser.parse_args()
    if (args.root_cache or args.traversal != "plain") and args.mode != "check":
        parser.error("the traversal and root cache options are for check")
    if args.split_first is not None and (not args.root_cache or len(args.types or []) != 1):
        parser.error("--split-first requires --root-cache and a single selected type")
    if args.mode == "census":
        census()
        return
    if args.mode == "report":
        report(table(args.census), args.pilot_order or HERE / "logs/s7_prefix11_pilot.tsv", args.results)
        return
    if not args.binary:
        parser.error("this mode requires --binary")
    if args.mode == "controls":
        controls(args.binary.resolve())
        return
    rows = table(args.census)
    by_graph = {row["graph6"]: row for row in rows}
    if args.types:
        by_number = {int(row["type"]): row for row in rows}
        if len(set(args.types)) != len(args.types) or not set(args.types) <= by_number.keys():
            parser.error("unknown or repeated type")
        rows = [by_number[number] for number in args.types]
    if args.pilot_order:
        costs = {r["graph6"]: float(r["projected_s"]) for r in table(args.pilot_order)}
        rows.sort(key=lambda row: (costs[row["graph6"]], int(row["type"])))
    if args.shard:
        i, k = args.shard
        if not 0 <= i < k:
            parser.error("--shard needs 0 <= I < K")
        rows = rows[i::k]
    if args.skip_done:
        if args.mode not in ("pilot", "check"):
            parser.error("--skip-done is for pilot or check")
        previous = [r for path in args.skip_done for r in table(path)]
        assert all(r["type"] == by_graph[r["graph6"]]["type"] for r in previous)
        if args.mode == "pilot":
            assert all(int(r["samples"]) == args.samples and float(r["projected_s"]) >= 0
                       for r in previous)
        else:
            assert all(r["failed"] == "0" and r["upper_bound"] == "2" and int(r["visits"]) > 0
                       and all(r[key] == by_graph[r["graph6"]][key]
                               for key in ("orders", "orbits", "pairs")) for r in previous)
        done = {r["graph6"] for r in previous}
        rows = [r for r in rows if r["graph6"] not in done]
    if args.mode in ("compare", "compare-projection"):
        if args.samples < 1:
            parser.error("--samples must be positive")
        comparison = crosscheck if args.mode == "compare" else compare_projection
        comparison(rows, args.samples, args.binary.resolve())
    elif args.mode == "pilot":
        if args.samples < 2:
            parser.error("--samples must be at least two")
        pilot(rows, args.samples, args.binary.resolve())
    else:
        exhaust(rows, args.binary.resolve(), args.root_cache, args.split_first, args.traversal)


if __name__ == "__main__":
    main()

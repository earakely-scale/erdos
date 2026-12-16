"""Generate the S7 graphs, run the C certificate search, and check exact split sums."""
import argparse
import hashlib
import importlib.util
import itertools
import json
import math
from pathlib import Path
import random
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor, as_completed
from fractions import Fraction

if not __debug__:
    raise SystemExit("This checker requires assertions")

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "search"))
from graphs import canon


def cycle(n):
    return canon([(1 << ((v - 1) % n)) | (1 << ((v + 1) % n)) for v in range(n)])


def short_odd_walk(adj):
    """An odd closed walk of length at most five contains a 3- or 5-cycle."""
    for v in range(len(adj)):
        reached = 1 << v
        for length in range(1, 6):
            following = 0
            for u, nb in enumerate(adj):
                if reached & (1 << u):
                    following |= nb
            reached = following
            if length % 2 and reached & (1 << v):
                return True
    return False


# Generator counts (S7graphs10.md): 7-9 from S7graphs.md, 10 and 11 new here.
COUNTS = {7: 1, 8: 3, 9: 22, 10: 136, 11: 1094}


def graphs_by_size(max_n=9):
    # A shortest odd cycle is induced. Deleting a vertex off a shortest odd cycle
    # keeps odd girth >= 7 and non-bipartiteness, so extend every graph on n - 1
    # vertices by one vertex and add C_n itself for odd n.
    assert 9 <= max_n <= 11
    graphs = {5: [cycle(5)], 7: [cycle(7)]}
    for n in range(8, max_n + 1):
        extensions = set()
        for adj in graphs[n - 1]:
            for nb in range(1 << (n - 1)):
                enlarged = [row | (((nb >> u) & 1) << (n - 1))
                            for u, row in enumerate(adj)] + [nb]
                if not short_odd_walk(enlarged):
                    extensions.add(canon(enlarged))
        if n % 2:
            extensions.add(cycle(n))
        graphs[n] = sorted(extensions)
    assert [len(graphs[n]) for n in range(7, max_n + 1)] == [
        COUNTS[n] for n in range(7, max_n + 1)]
    return graphs


def graph6(adj):
    n = len(adj)
    bits = "".join(str((adj[j] >> i) & 1) for j in range(n) for i in range(j))
    bits += "0" * (-len(bits) % 6)
    return chr(63 + n) + "".join(chr(63 + int(bits[k:k + 6], 2))
                                 for k in range(0, len(bits), 6))


def edges(adj):
    return [(i, j) for i, j in itertools.combinations(range(len(adj)), 2)
            if adj[i] & (1 << j)]


def automorphisms(adj):
    """Extend a bijection vertex by vertex, preserving every tested adjacency."""
    n = len(adj)

    def extend(images, used):
        v = len(images)
        if v == n:
            yield tuple(images)
            return
        for w in range(n):
            if used & (1 << w) or adj[w].bit_count() != adj[v].bit_count():
                continue
            if all((adj[v] >> u) & 1 == (adj[w] >> image) & 1
                   for u, image in enumerate(images)):
                yield from extend(images + [w], used | (1 << w))

    yield from extend([], 0)


def pattern_orbits(adj):
    """Orbit representatives (I, top edge), with I disjoint from that edge."""
    masks = [(1 << u) | (1 << v) for u, v in edges(adj)]
    actions = []
    for perm in automorphisms(adj):
        image = [0] * (1 << len(adj))
        for mask in range(1, len(image)):
            bit = mask & -mask
            image[mask] = image[mask ^ bit] | (1 << perm[bit.bit_length() - 1])
        actions.append((image, tuple(masks.index(image[e]) for e in masks)))
    reps, seen = [], set()
    for i in range(1 << len(adj)):
        for top, e in enumerate(masks):
            if (i, top) in seen or i & e:
                continue
            orbit = {(p[i], pe[top]) for p, pe in actions}
            assert seen.isdisjoint(orbit)
            seen.update(orbit)
            reps.append((i, top))
    assert len(seen) == len(masks) * (1 << (len(adj) - 2))
    return reps, len(actions), len({pe for _, pe in actions})


def run(binary, mode, adj, data, extra=()):
    command = [str(binary), mode, *map(str, extra), str(len(adj)), *map(str, adj)]
    return subprocess.run(command, input=data, text=True, stdout=subprocess.PIPE,
                          check=True).stdout


def chunks_for(m):
    """Independent C runs per graph; each finds the exact maximum over its patterns."""
    return 1 if m <= 14 else 1 << (m - 14)


def check_run(result, requests, n, m, threshold):
    assert int(result["requests"]) == requests
    assert int(result["tails"]) == requests * math.factorial(m - 1)
    assert int(result["denom"]) == 1 << n
    if threshold is None:
        assert "threshold" not in result and "scaled" in result
    else:
        assert result["threshold"] == str(threshold) and result["above"] in ("0", "1")
        assert ("scaled" in result) == (result["above"] == "1")
        if result["above"] == "1":
            assert int(result["scaled"]) > threshold


def run_chunk(binary, adj, reps, cache, key, threshold=None):
    """threshold: None for the exact maximum, else T in scaled units (B * 2^n)."""
    if cache is not None and key in cache:
        return cache[key]
    data = "".join(f"{i} {top}\n" for i, top in reps)
    if threshold is None:
        output = run(binary, "survey", adj, data)
    else:
        output = run(binary, "threshold", adj, data, (threshold,))
    result = dict(field.split("=") for field in output.split())
    check_run(result, len(reps), len(adj), len(edges(adj)), threshold)
    return result


def threshold_scaled(bound, n):
    """T in scaled units for the bound B, which must be a multiple of 2^-n."""
    t = bound * (1 << n)
    assert t.denominator == 1 and t >= 0, (bound, n)
    return int(t)


def check_witness(adj, n, result):
    """Evaluate a reported order directly (as survey does); return its exact B."""
    order = tuple(map(int, result["order"].split(",")))
    i = int(result["I"])
    actual, bound = split_sums(n, *rule_masks(adj, order, range(n)), i)
    u, v = edges(adj)[order[0]]
    assert not (i & ((1 << u) | (1 << v)))
    value = Fraction(bound, 1 << (n - i.bit_count()))
    assert actual <= bound and value == Fraction(int(result["scaled"]),
                                                 int(result["denom"]))
    return value, i, order, bound


def threshold_row(n, adj, m, aut, edge_action, reps, keys, cache, bound):
    """Threshold mode: B <= bound unless a run reports (and we verify) a tail above it."""
    t = threshold_scaled(bound, n)
    done = [cache[key] for key in keys if key in cache]
    for r in done:
        assert r["threshold"] == str(t) and int(r["denom"]) == 1 << n
    above = [r for r in done if r["above"] == "1"]
    cpu = sum(float(r["cpu"]) for r in done)
    nodes = sum(int(r["nodes"]) for r in done)
    found = None
    if above:
        best = max(above, key=lambda r: int(r["scaled"]))
        value, i, order, total = check_witness(adj, n, best)
        assert value > bound
        found = value
    if len(done) < len(keys):
        print(f"PARTIAL {n} {graph6(adj)} {m}: {len(done)}/{len(keys)} threshold runs"
              f" (B <= {bound}?), cpu_s {cpu:.1f}, prefix_nodes {nodes},"
              f" above: {found if found is not None else 'none so far'}", flush=True)
        return found
    tails = sum(int(r["tails"]) for r in done)
    assert tails == len(reps) * math.factorial(m - 1)
    assert sum(int(r["requests"]) for r in done) == len(reps)
    shown = f"<={max(Fraction(2), bound)}" if found is None else max(Fraction(2), found)
    print(n, graph6(adj), m, aut, math.factorial(m), math.factorial(m) // edge_action,
          len(reps), tails, nodes, shown, "%.6f" % cpu, flush=True)
    if found is None:
        print(f"  max B <= {max(Fraction(2), bound)} [threshold {bound}]: no run found"
              f" a tail with B > {bound}", flush=True)
    else:
        print(f"  threshold {bound}: a run found B = {found} > {bound}, the exact"
              f" off-top maximum; witness I={i} edge_order={list(order)}"
              f" sum={total} splits={1 << (n - i.bit_count())}", flush=True)
    return found


def combine(results):
    """Keep the largest witnessed value, or above=0 if every run reports it."""
    witnessed = (r for r in results if "scaled" in r)
    best = max(witnessed, key=lambda r: Fraction(int(r["scaled"]), int(r["denom"])),
               default=results[0])
    total = dict(best)
    for field in ("requests", "tails", "nodes"):
        total[field] = str(sum(int(r[field]) for r in results))
    total["cpu"] = "%.6f" % sum(float(r["cpu"]) for r in results)
    return total


def cached_splits(cache):
    """Index sub-runs by whole-chunk key and stride, including any threshold in the key."""
    layouts = {}
    for key in cache:
        match = re.fullmatch(r"(\S+ [0-9]+/[0-9]+) ([0-9]+)/([0-9]+)( T[0-9]+)?", key)
        if match:
            chunk, index, size, suffix = match.groups()
            i, s = int(index), int(size)
            assert s >= 2 and 0 <= i < s
            layouts.setdefault(chunk + (suffix or ""), {}).setdefault(s, set()).add(i)
    return layouts


def plan_subruns(key, part, layouts, requested):
    """Reuse a complete partition if one exists, else take the requested stride."""
    for size, indices in sorted(layouts.items()):
        if indices == set(range(min(size, len(part)))):
            break
    else:
        size = requested
    if size is None:
        return []
    graph, chunk, *suffix = key.split()
    return [(part[i::size], " ".join((graph, chunk, f"{i}/{size}", *suffix)))
            for i in range(min(size, len(part)))]


def survey(binary, graphs, jobs=1, cache_path=None, min_n=5, max_m=None,
           recheck=0, seed=530, only_graphs=None, only_chunks=None, threshold=None,
           split=None):
    """threshold: None for exact runs, else a bound B (Fraction); its runs use
    cache keys ending in " T<scaled>", so they never mix with exact runs."""
    if split is not None and split < 2:
        raise ValueError("split must be at least 2")
    cache = {}
    if cache_path and cache_path.exists():
        for line in cache_path.read_text().splitlines():
            record = json.loads(line)
            cache[record["key"]] = record["result"]
    layouts = cached_splits(cache)
    exact_split_graphs = {key.split()[0] for key in layouts
                          if len(key.split()) == 2 and key not in cache}
    subruns = {}
    work = []
    pending = []
    skipped = {}
    not_run = []
    for n, group in graphs.items():
        if n < min_n:
            continue
        for adj in group:
            m = len(edges(adj))
            g6 = graph6(adj)
            if only_graphs is not None and g6 not in only_graphs:
                continue
            over_limit = max_m is not None and m > max_m
            if over_limit:
                skipped[n, m] = skipped.get((n, m), 0) + 1
                not_run.append((n, m, g6))
                # The not-run listing counts each complete exact partition as one chunk.
                if g6 not in exact_split_graphs:
                    continue
            reps, aut, edge_action = pattern_orbits(adj)
            k = min(chunks_for(m), len(reps))
            t = (threshold_scaled(threshold, n)
                 if threshold is not None and not over_limit else None)
            suffix = "" if t is None else f" T{t}"
            keys = [f"{g6} {j}/{k}{suffix}" for j in range(k)]
            parts = [reps[j::k] for j in range(k)]
            for j, (key, part) in enumerate(zip(keys, parts)):
                if key in cache:
                    continue
                selected = not over_limit and (only_chunks is None or j in only_chunks)
                runs = plan_subruns(key, part, layouts.get(key, {}),
                                    split if selected else None)
                if runs:
                    subruns[key] = runs
                for patterns, run_key in runs or [(part, key)]:
                    if run_key in cache:
                        check_run(cache[run_key], len(patterns), n, m, t)
                    elif selected:
                        pending.append((m, adj, patterns, run_key, t))
            if not over_limit:
                work.append((n, adj, m, reps, aut, edge_action, keys, parts))
    if pending:
        # Cheapest edge counts first, so that whole edge counts finish early.
        pending.sort(key=lambda item: item[0])
        out = open(cache_path, "a") if cache_path else None

        def task(item):
            _, adj, part, key, t = item
            return key, run_chunk(binary, adj, part, None, key, t)

        with ThreadPoolExecutor(max_workers=jobs) as pool:
            # Record each run as soon as it finishes, so that an interrupted
            # survey loses only the runs still in progress.
            for future in as_completed([pool.submit(task, item) for item in pending]):
                key, result = future.result()
                cache[key] = result
                if out:
                    out.write(json.dumps({"key": key, "result": result}) + "\n")
                    out.flush()
        if out:
            out.close()
    # Only actual C runs go to disk. A complete partition supplies its parent in memory.
    for key, runs in subruns.items():
        cache[key] = combine([cache[subkey] for _, subkey in runs])
    print("n graph6 edges aut raw_lists edge_order_orbits pattern_orbits"
          " certified_tails prefix_nodes max_B cpu_s", flush=True)
    exceed = []
    totals = {}
    for n, adj, m, reps, aut, edge_action, keys, parts in work:
        if threshold is not None:
            found = threshold_row(n, adj, m, aut, edge_action, reps, keys, cache,
                                  threshold)
            if found is not None and n >= 10 and found > 2:
                exceed.append((n, graph6(adj), found))
                print("  MAX B EXCEEDS 2: needs the exact |K| check", flush=True)
            continue
        done = [cache[key] for key in keys if key in cache]
        if len(done) < len(keys):
            # Measurement only (--chunks): not a result for this graph.
            part_max = max([Fraction(int(r["scaled"]), int(r["denom"])) for r in done]
                           + [Fraction(2)])
            cpu = sum(float(r["cpu"]) for r in done)
            print(f"PARTIAL {n} {graph6(adj)} {m}: {len(done)}/{len(keys)} runs,"
                  f" cpu_s {cpu:.1f}, projected per graph"
                  f" {cpu / max(1, len(done)) * len(keys):.0f} cpu_s,"
                  f" max B so far {part_max}", flush=True)
            if part_max != 2:
                exceed.append((n, graph6(adj), part_max))
                print("  MAX B EXCEEDS 2: needs the exact |K| check", flush=True)
            continue
        if True:
            result = combine([cache[key] for key in keys])
            assert int(result["requests"]) == len(reps)
            assert int(result["tails"]) == len(reps) * math.factorial(m - 1)
            disjoint_max = Fraction(int(result["scaled"]), int(result["denom"]))
            order = tuple(map(int, result["order"].split(",")))
            i = int(result["I"])
            # Independently evaluate a completed order attaining the reported bound.
            direct = rule_masks(adj, order, range(n))
            actual, bound = split_sums(n, *direct, i)
            den = 1 << (n - i.bit_count())
            u, v = edges(adj)[order[0]]
            assert not (i & ((1 << u) | (1 << v)))
            assert actual <= bound and disjoint_max == Fraction(bound, den)
            maximum = max(2, disjoint_max)  # I meeting the top edge; I = V attains 2.
            print(n, graph6(adj), m, aut, math.factorial(m),
                  math.factorial(m) // edge_action, len(reps), result["tails"],
                  result["nodes"], maximum, result["cpu"], flush=True)
            print(f"  off-top B witness I={i} edge_order={list(order)}"
                  f" sum={bound} splits={den}", flush=True)
            row = totals.setdefault((n, m), [0, 0, 0, 0, 0, 0, 0.0, 0])
            for j, value in enumerate((1, math.factorial(m),
                                       math.factorial(m) // edge_action, len(reps),
                                       int(result["tails"]), int(result["nodes"]),
                                       float(result["cpu"]), len(keys))):
                row[j] += value
            row.append(maximum)
            if n <= 9:
                assert maximum == disjoint_max == (Fraction(9, 4) if n == 5 else 2)
            elif maximum != 2:
                assert maximum > 2
                exceed.append((n, graph6(adj), maximum))
                print("  MAX B EXCEEDS 2: needs the exact |K| check", flush=True)
    counts = {n: sum(1 for w in work if w[0] == n) for n in graphs if n >= min_n}
    print("graphs surveyed by n:", counts, flush=True)
    if any(n >= 10 for n, _ in totals):
        print("totals by (n, m) for n >= 10: graphs raw_lists edge_order_orbits"
              " pattern_orbits certified_tails prefix_nodes cpu_s runs max_B",
              flush=True)
        for (n, m), row in sorted(totals.items()):
            if n >= 10:
                print(f"  n={n} m={m}", *row[:6], "%.1f" % row[6], row[7],
                      max(row[8:]), flush=True)
    if skipped:
        print(f"NOT RUN (edges > {max_m}), graphs by (n, m):",
              dict(sorted(skipped.items())), flush=True)
        # Graph ids for follow-ups: numbered within each (n, m) in survey order,
        # with the runs already in the cache (keys "graph6 j/k").
        number = {}
        for n, m, g6 in sorted(not_run, key=lambda t: (t[0], t[1])):
            number[n, m] = number.get((n, m), 0) + 1
            runs = [(key, r) for key, r in cache.items() if key.split()[0] == g6
                    and len(key.split()) == 2]  # exact runs only
            k = runs[0][0].split()[1].split("/")[1] if runs else "?"
            cpu = sum(float(r["cpu"]) for _, r in runs)
            projected = (f" projected_cpu_s {cpu / len(runs) * int(k):.0f}"
                         f" max_B_so_far {max([Fraction(2)] + [Fraction(int(r['scaled']), int(r['denom'])) for _, r in runs])}"
                         if runs else "")
            print(f"  not run n={n} m={m} #{number[n, m]} {g6}"
                  f" cached_runs {len(runs)}/{k} cpu_s {cpu:.1f}{projected}",
                  flush=True)
    assert not exceed, exceed
    if recheck:
        rerun_from_scratch(binary, work, cache, recheck, seed, jobs, subruns)


def rerun_from_scratch(binary, work, cache, count, seed, jobs, subruns=None):
    """Rerun randomly chosen graphs of the largest n without the cache."""
    top = max(w[0] for w in work)
    pool = [w for w in work if w[0] == top and all(key in cache for key in w[6])]
    chosen = random.Random(seed).sample(pool, min(count, len(pool)))
    print(f"rerun from scratch: {len(chosen)} random graphs with n={top},"
          f" seed {seed}", flush=True)
    subruns = subruns or {}
    items = [(adj, patterns, run_key) for _, adj, _, _, _, _, keys, parts in chosen
             for part, key in zip(parts, keys)
             for patterns, run_key in subruns.get(key, [(part, key)])]

    def task(item):
        adj, part, key = item
        return key, run_chunk(binary, adj, part, None, key)

    with ThreadPoolExecutor(max_workers=jobs) as pool_:
        fresh = dict(pool_.map(task, items))
    for n, adj, m, reps, aut, edge_action, keys, parts in chosen:
        run_keys = [run_key for part, key in zip(parts, keys)
                    for _, run_key in subruns.get(key, [(part, key)])]
        for key in run_keys:
            old = {f: v for f, v in cache[key].items() if f != "cpu"}
            new = {f: v for f, v in fresh[key].items() if f != "cpu"}
            assert old == new, (key, old, new)
        result = combine([fresh[key] for key in run_keys])
        maximum = max(2, Fraction(int(result["scaled"]), int(result["denom"])))
        print("  rerun", n, graph6(adj), m, len(run_keys), "runs", result["tails"],
              result["nodes"], maximum, result["cpu"], "= cached", flush=True)


def rule_masks(adj, order, vertices, reference=None):
    n = len(adj)
    es = edges(adj)
    if reference:
        f = reference.rule_from_orders(adj, [es[j] for j in order], vertices)
        pv = reference.pivots(n, f)
    else:
        structures = [(1 << es[j][0]) | (1 << es[j][1]) for j in order]
        structures.extend(1 << v for v in vertices)
        f = [next((a for a in structures if (x & a) == a), 0) for x in range(1 << n)]
        pv = [sum((1 << v) & f[x | (1 << v)] for v in range(n)) for x in range(1 << n)]
    return f, pv


def split_sums(n, f, pv, intersection):
    full = (1 << n) - 1
    d = full ^ intersection
    actual = bound = 0
    s = d
    while True:
        x, y = intersection | s, full ^ s
        k = (pv[x] & pv[y]).bit_count()
        if f[x].bit_count() < 2:
            assert f[y].bit_count() == 2
            b = bool(x & pv[y]) + (f[y] & ~x).bit_count()
        elif f[y].bit_count() < 2:
            b = bool(y & pv[x]) + (f[x] & ~y).bit_count()
        else:
            b = k
        assert k <= b
        actual += k
        bound += b
        if s == 0:
            return actual, bound
        s = (s - 1) & d


def check_rules(binary, adj, rules, reference, digest):
    n = len(adj)
    rule_input = "".join(" ".join(map(str, (*e, *v))) + "\n" for e, v in rules)
    rows = run(binary, "evaluate", adj, rule_input).splitlines()
    assert len(rows) == len(rules)
    largest = Fraction(0)
    witness = None
    for (order, vertices), row in zip(rules, rows):
        f, pv = rule_masks(adj, order, vertices, reference)
        values = list(map(int, row.split()))
        assert len(values) == 2 << n
        for i in range(1 << n):
            actual, bound = split_sums(n, f, pv, i)
            assert (actual, bound) == (values[2 * i], values[2 * i + 1])
            den = 1 << (n - i.bit_count())
            if actual * largest.denominator > largest.numerator * den:
                largest = Fraction(actual, den)
                witness = (order, vertices, i, actual, den)
        digest.update((row + "\n").encode("ascii"))
    return largest, witness


def direct_controls(graphs):
    """Unpruned Python enumeration of B, independent of the C search and symmetry."""
    for n in (5, 7):
        adj = graphs[n][0]
        m = len(edges(adj))
        best_scaled = 0
        for order in itertools.permutations(range(m)):
            f, pv = rule_masks(adj, order, range(n))
            for i in range(1 << n):
                _, bound = split_sums(n, f, pv, i)
                best_scaled = max(best_scaled, bound << i.bit_count())
        largest = Fraction(best_scaled, 1 << n)
        assert largest == (Fraction(9, 4) if n == 5 else 2)
        print(f"C{n} plain Python: {math.factorial(m)} orders, all intersections,"
              f" maximum B={largest}", flush=True)


def two_colourable(adj):
    colour = [-1] * len(adj)
    for start in range(len(adj)):
        if colour[start] >= 0:
            continue
        colour[start], stack = 0, [start]
        while stack:
            v = stack.pop()
            for u in range(len(adj)):
                if (adj[v] >> u) & 1:
                    if colour[u] < 0:
                        colour[u] = 1 - colour[v]
                        stack.append(u)
                    elif colour[u] == colour[v]:
                        return False
    return True


def sampled_completeness(graphs, samples, seed):
    """Random graphs with no odd closed walk of length <= 5, grown edge by edge in a
    random order and stopped at a random length, must canonicalize into the list."""
    for n in range(10, max(graphs) + 1):
        rng = random.Random(seed + n)
        known = set(graphs[n])
        for adj in graphs[n]:
            assert not short_odd_walk(adj) and not two_colourable(adj)
        pairs = list(itertools.combinations(range(n), 2))
        found, hits = set(), 0
        for _ in range(samples):
            adj = [0] * n
            rng.shuffle(pairs)
            for u, v in pairs[:rng.randrange(n, len(pairs) + 1)]:
                adj[u] |= 1 << v
                adj[v] |= 1 << u
                if short_odd_walk(adj):
                    adj[u] ^= 1 << v
                    adj[v] ^= 1 << u
            if not two_colourable(adj):
                code = canon(adj)
                assert code in known, adj
                found.add(code)
                hits += 1
        print(f"n={n}: {len(graphs[n])} graphs, all odd girth >= 7 and non-bipartite;"
              f" {samples} random samples, {hits} non-bipartite, all in the list,"
              f" {len(found)} distinct graphs hit", flush=True)


def crosscheck(binary, graphs, args):
    reference = None
    if args.reference:
        spec = importlib.util.spec_from_file_location("reference_alpha2", args.reference)
        reference = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(reference)
        # tf_graphs(11) (about 10^5 triangle-free graphs) is too slow in Python;
        # n = 11 is covered by the sampled completeness check below.
        for n in range(7, min(max(graphs), 10) + 1):
            from_ref = [g for g in reference.tf_graphs(n)
                        if not reference.bipartite(g) and reference.odd_girth(g) >= 7]
            assert from_ref == graphs[n]
        print("alpha2_check.py generator agrees graph by graph for n=7..%d."
              % min(max(graphs), 10), flush=True)
    source = "alpha2_check.py rule_from_orders/pivots" if reference else "direct priority rule"
    print(f"Rule source: {source}; seed={args.seed}; random rules/graph={args.rules}", flush=True)
    digest = hashlib.sha256()
    count = patterns = 0
    for n, group in graphs.items():
        if n >= 10:
            # Sampled new graphs: args.per_n evenly spaced ones, plus the densest one.
            densest = max(range(len(group)), key=lambda g: (len(edges(group[g])), g))
            chosen = sorted({j * len(group) // args.per_n for j in range(args.per_n)}
                            | {densest})
        else:
            chosen = range(len(group))
        for gi in chosen:
            adj = group[gi]
            m = len(edges(adj))
            rng = random.Random(args.seed + 1000 * n + gi)
            rules = [(rng.sample(range(m), m), rng.sample(range(n), n))
                     for _ in range(args.rules)]
            maximum, witness = check_rules(binary, adj, rules, reference, digest)
            count += len(rules)
            patterns += len(rules) << n
            print(f"n={n} graph6={graph6(adj)} rules={len(rules)}"
                  f" max_sampled_actual={maximum}", flush=True)
            if n == 5:
                if maximum <= 2:
                    # The negative control also works for a single random sample.
                    known = [([1, 0, 4, 3, 2], [4, 2, 3, 0, 1])]
                    maximum, witness = check_rules(binary, adj, known, reference,
                                                   hashlib.sha256())
                assert maximum > 2
                print("  actual excess: edge_order=%s vertex_order=%s I=%d sum=%d splits=%d"
                      % witness, flush=True)
            else:
                assert maximum == 2
    print(f"{count} random rules, {patterns} pattern sums each for actual and B;"
          f" sha256={digest.hexdigest()}")
    direct_controls(graphs)
    if max(graphs) >= 10:
        sampled_completeness(graphs, args.samples, args.seed)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("survey", "crosscheck"))
    parser.add_argument("binary", type=Path, help="compiled s7_graphs.c executable")
    parser.add_argument("--reference", type=Path, help="path to alpha2_check.py")
    parser.add_argument("--rules", type=int, default=100)
    parser.add_argument("--seed", type=int, default=530)
    parser.add_argument("--max-n", type=int, default=9, choices=(9, 10, 11))
    parser.add_argument("--min-n", type=int, default=5,
                        help="survey only graphs with at least this many vertices")
    parser.add_argument("--max-m", type=int,
                        help="survey only graphs with at most this many edges")
    parser.add_argument("--recheck", type=int, default=0,
                        help="after the survey, rerun this many random graphs of"
                             " the largest n without the cache (seed --seed)")
    parser.add_argument("--graphs", nargs="+", metavar="GRAPH6",
                        help="survey only these graphs (graph6 strings)")
    parser.add_argument("--chunks", type=int, nargs="+", metavar="J",
                        help="start only runs with these chunk indices j (cost"
                             " measurement); incomplete graphs print as PARTIAL")
    parser.add_argument("--split", type=int, metavar="S",
                        help="survey each pending chunk in separately cached strides"
                             " i::S (S >= 2)")
    parser.add_argument("--jobs", type=int, default=1, help="parallel C runs")
    parser.add_argument("--threshold", type=Fraction, metavar="B",
                        help="decide max B <= B instead of computing the maximum"
                             " (incumbent seeded at B; S7threshold.md); separate"
                             " cache keys")
    parser.add_argument("--cache", type=Path,
                        help="JSON-lines file of finished C runs (resume)")
    parser.add_argument("--samples", type=int, default=20000,
                        help="random graphs per n >= 10 for the completeness check")
    parser.add_argument("--per-n", type=int, default=8,
                        help="crosscheck this many evenly spaced graphs (plus the"
                             " densest) for each n >= 10")
    args = parser.parse_args()
    if min(args.rules, args.jobs, args.per_n, args.samples) < 1:
        parser.error("--rules, --jobs, --per-n and --samples must be positive")
    if args.split is not None and (args.mode != "survey" or args.split < 2):
        parser.error("--split requires survey mode and S >= 2")
    if args.threshold is not None and (args.mode != "survey" or args.recheck
                                       or args.threshold < 0):
        parser.error("--threshold B >= 0 works with survey only, without --recheck")
    graphs = graphs_by_size(args.max_n)
    print("Core augmentation: " + ", ".join(
        f"{COUNTS[n]} at {n}" for n in range(7, args.max_n + 1))
        + " (including odd cycles); C5 control.", flush=True)
    if args.mode == "survey":
        survey(args.binary.resolve(), graphs, args.jobs, args.cache, args.min_n,
               args.max_m, args.recheck, args.seed,
               set(args.graphs) if args.graphs else None,
               set(args.chunks) if args.chunks is not None else None,
               args.threshold, args.split)
    else:
        crosscheck(args.binary.resolve(), graphs, args)
    print("rc=0", flush=True)


if __name__ == "__main__":
    main()

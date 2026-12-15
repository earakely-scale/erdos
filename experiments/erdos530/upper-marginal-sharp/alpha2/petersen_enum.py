#!/usr/bin/env python3
"""Enumerate generic maximum-cardinality matching rules within singleton orders of L(K5)."""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, permutations
from math import lcm, sqrt
from multiprocessing import Pool
from pathlib import Path
import random
from statistics import variance
import sys
from time import process_time

if not __debug__:
    raise SystemExit("run without -O so that the enumeration checks execute")

sys.path.insert(0, str(Path(__file__).resolve().parent))
from petersen import EDGES, N, PAIRS, PETERSEN, cert, check_boxes, check_table, largest_matchings


def edge_id(u, v):
    return EDGES.index((min(u, v), max(u, v)))


PAIR_VERTICES = {s: tuple(i for i in range(N) if s >> i & 1) for s in PAIRS}
# On the union of any two different matchings, retain every competing size-two matching.
SUPPORTS = sorted({a | b for a, b in combinations(PAIRS, 2)})
CONTESTS = [tuple(s for s in PAIRS if x & s == s) for x in SUPPORTS]


def star_orders(edge_order):
    stars = [[] for _ in range(5)]
    for u, v in edge_order:
        stars[u].append(v)
        stars[v].append(u)
    return tuple(tuple(star) for star in stars)


def normalize(stars, root):
    """Label root 4, and label its four neighbours by decreasing incident-edge weight."""
    old = stars[root] + (root,)
    new = {v: i for i, v in enumerate(old)}
    return tuple(tuple(new[w] for w in stars[v]) for v in old)


def orientations():
    """All realizable orders on the five stars, modulo permutations of the five K5 vertices."""
    star = [(v, 4) for v in range(4)]
    other = tuple(e for e in EDGES if 4 not in e)
    rooted = set()
    for slots in combinations(range(N), 4):
        order = [None] * N
        for i, edge in zip(slots, star):
            order[i] = edge
        rest = [i for i in range(N) if i not in slots]
        for tail in permutations(other):
            for i, edge in zip(rest, tail):
                order[i] = edge
            rooted.add(star_orders(order))
    representatives = []
    while rooted:
        stars = rooted.pop()
        orbit = {normalize(stars, r) for r in range(5)}
        assert len(orbit) == 5 and stars in orbit and (orbit - {stars}) <= rooted
        rooted.difference_update(orbit)
        representatives.append(min(orbit))
    return sorted(representatives)


def face_statistics(reps):
    """For every star order, determine which induced pentagons force a negative root slack."""
    # Inclusion-exclusion on the nonempty set of sources in an acyclic orientation.
    # An independent source set consists of one K5 edge or two disjoint edges.
    counts = [1]
    for x in range(1, 1 << N):
        single = sum(counts[x ^ (1 << i)] for i in range(N) if x >> i & 1)
        double = sum(counts[x ^ s] for s in PAIRS if x & s == s)
        counts.append(single - double)
    assert counts[-1] == 120 * len(reps)
    print(f"labelled star orders by source inclusion-exclusion={counts[-1]} "
          f"classes_mod_S5={len(reps)}")

    cycle = tuple((1 << ((i + 1) % 5)) | (1 << ((i - 1) % 5)) for i in range(5))
    edges = cert.alpha.edges(cycle)
    nonedges = [pair for pair in combinations(range(5), 2) if pair not in edges]
    values = defaultdict(set)
    for order in permutations(range(5)):
        rank = {v: i for i, v in enumerate(order)}
        pattern = tuple(rank[u] < rank[v] for u, v in nonedges)
        # Two cycle edges sharing a vertex must follow the singleton ranking of
        # their opposite endpoints. Allow all orders satisfying this necessary condition.
        for pairs in permutations(edges):
            priority = {e: j for j, e in enumerate(pairs)}
            if any((priority[e] < priority[f]) !=
                   (sum(rank[i] for i in e) < sum(rank[i] for i in f))
                   for e, f in combinations(edges, 2) if set(e) & set(f)):
                continue
            table = cert.alpha.rule_from_orders(cycle, pairs, order)
            pivots = cert.alpha.pivots(5, table)
            values[pattern].add(sum((pivots[x] & pivots[31 ^ x]).bit_count() for x in range(32)))
    outcomes = Counter(tuple(sorted(v)) for v in values.values())
    assert outcomes == {(68,): 10, (56, 60): 10, (60,): 10}
    print(f"local singleton patterns by possible numerators over 32: {dict(sorted(outcomes.items()))}")
    # The nonedges of the Petersen pentagon form the incident-edge cycle in K5.
    around = (0, 2, 4, 1, 3)
    for pattern, numerators in values.items():
        ahead = dict(zip(nonedges, pattern))
        directions = [ahead[u, v] if u < v else not ahead[v, u]
                      for u, v in zip(around, around[1:] + around[:1])]
        peaks = sum(b and not directions[i-1] for i, b in enumerate(directions))
        assert (min(numerators) > 64) == (peaks == 2)

    faces = {}
    for p in permutations(range(N), 5):
        if p[0] != min(p) or p[1] > p[-1] or not all(
                PETERSEN[p[i]] >> p[(i+1) % 5] & 1 for i in range(5)):
            continue
        tests = []
        for i, j in nonedges:
            e, f = set(EDGES[p[i]]), set(EDGES[p[j]])
            v, = e & f
            u, = e - {v}
            w, = f - {v}
            tests.append((v, u, w))
        faces[sum(1 << i for i in p)] = tests
    assert len(faces) == 12
    cuts = sorted(range(1 << N), key=int.bit_count)
    obstructions, transversal = Counter(), Counter()
    for stars in reps:
        negative = []
        for face, tests in faces.items():
            pattern = tuple(stars[v].index(u) < stars[v].index(w) for v, u, w in tests)
            if min(values[pattern]) > 64:
                negative.append(face)
        obstructions[len(negative)] += 1
        transversal[next(s.bit_count() for s in cuts if all(s & face for face in negative))] += 1
    assert sum(obstructions.values()) == len(reps) and min(obstructions) == 3
    print(f"forced_17/8_faces:orders={dict(sorted(obstructions.items()))}")
    print(f"minimum_coordinates_hitting_these_faces:orders={dict(sorted(transversal.items()))}")
    # Independent recurrence over subsets of the ten edges in increasing weight order.
    # Adding uv contributes the product of the current degrees of u and v.
    incident = [sum(1 << i for i, e in enumerate(EDGES) if v in e) for v in range(5)]
    least, most = [0], [0]
    for x in range(1, 1 << N):
        costs = []
        for i, (u, v) in enumerate(EDGES):
            if x >> i & 1:
                prev = x ^ (1 << i)
                cost = (incident[u] & prev).bit_count() * (incident[v] & prev).bit_count()
                costs.append((prev, cost))
        least.append(min(least[prev] + cost for prev, cost in costs))
        most.append(max(most[prev] + cost for prev, cost in costs))
    assert (least[-1] - 22, most[-1] - 22) == (min(obstructions), max(obstructions))
    print(f"degree-product recurrence on {len(least)} edge sets: "
          f"min={least[-1]} max={most[-1]} two-peak cycles={least[-1]-22}..{most[-1]-22}")
    print("ALL FACE PATTERNS VERIFIED")


def comparisons(stars):
    """Singleton inequalities and the binary matching choices visible on 3- and 4-edge unions."""
    smaller = [1 << i for i in range(N)]
    rows = []
    for v, star in enumerate(stars):
        order = [edge_id(v, w) for w in star]
        for i, j in zip(order, order[1:]):
            smaller[i] |= 1 << j
            rows.append(cert.row(1 << i, 1 << j, N))
    for j in range(N):
        for i in range(N):
            if smaller[i] >> j & 1:
                smaller[i] |= smaller[j]

    def dominates(s, t):
        i, j = PAIR_VERTICES[s]
        k, l = PAIR_VERTICES[t]
        return ((smaller[i] >> k & 1 and smaller[j] >> l & 1) or
                (smaller[i] >> l & 1 and smaller[j] >> k & 1))

    pairs = []
    for alternatives in CONTESTS:
        possible = [s for s in alternatives if not any(
            dominates(t, s) for t in alternatives if s != t)]
        assert 1 <= len(possible) <= 2
        if len(possible) == 2:
            pairs.append(tuple(possible))
    assert len(pairs) == len(set(pairs))
    weights = generic(tuple(mask.bit_count() for mask in smaller))
    assert all(dot(r, weights) > 0 for r in rows)
    return rows, pairs, weights


def dot(row, weights):
    return sum(x * w for x, w in zip(row, weights))


def generic(weights):
    """Integer margin >=1 survives doubling the scale past every binary tie-breaking sum."""
    return tuple((1 << N) * (1 + w) + (1 << i) for i, w in enumerate(weights))


def feasible(rows, counts):
    """Return an integer witness or the row indices of a verified infeasible subsystem."""
    import numpy as np
    from scipy.optimize import linprog

    matrix = np.asarray(rows, dtype=float)
    options = {"presolve": False}
    res = linprog(np.zeros(N), A_ub=-matrix, b_ub=-np.ones(len(rows)), bounds=(1, None),
                  method="highs-ds", options=options)
    if res.success:
        weights = tuple(round(float(x) * 1000) for x in res.x)
        if min(weights) > 0 and all(dot(r, weights) > 0 for r in rows):
            counts["primal"] += 1
            return generic(weights), ()
    elif res.status == 2:
        # Rows sum to zero, so feasibility over all weights is equivalent to positive weights.
        # A nonzero nonnegative combination whose vector is zero excludes all strict solutions.
        eqs = np.vstack((matrix.T, np.ones(len(rows))))
        dual = linprog(np.zeros(len(rows)), A_eq=eqs, b_eq=[0] * N + [1], bounds=(0, None),
                       method="highs-ds", options=options)
        if dual.success:
            terms = [(j, Fraction(float(y)).limit_denominator(10**6))
                     for j, y in enumerate(dual.x) if y > 1e-10]
            den = lcm(*(y.denominator for _, y in terms))
            terms = [(j, int(y * den)) for j, y in terms]
            if (terms and all(y > 0 for _, y in terms)
                    and all(sum(y * rows[j][i] for j, y in terms) == 0 for i in range(N))):
                counts["farkas"] += 1
                return None, [j for j, _ in terms]
    # The accepted simplex decides in Fractions when a proposal does not check.
    counts["fallback"] += 1
    point = cert.lp_feasible(rows, N)
    if point is None:
        return None, range(len(rows))
    scale = lcm(*(w.denominator for w in point))
    weights = tuple(int(w * scale) for w in point)
    assert all(dot(r, weights) > 0 for r in rows)
    return generic(weights), ()


def enumerate_orientation(stars, rng):
    """Return the exact number of complete rules in a star order and a uniform witness among them."""
    rows, pairs, initial = comparisons(stars)
    signs = [cert.row(s, t, N) for s, t in pairs]
    n_fixed = len(rows)
    excluded = [set() for _ in signs]
    counts = Counter()
    chosen = None

    def visit(i, weights, path):
        nonlocal chosen
        if i == len(signs):
            assert all(dot(r, weights) > 0 for r in rows)
            counts["leaves"] += 1
            if rng.randrange(counts["leaves"]) == 0:
                chosen = weights
            return
        score = dot(signs[i], weights)
        assert score != 0
        first = signs[i] if score > 0 else tuple(-x for x in signs[i])
        bit = 1 << (2 * i + int(score < 0))
        opposite = 1 << (2 * i + int(score > 0))
        rows.append(first)
        visit(i + 1, weights, path | bit)
        rows[-1] = tuple(-x for x in first)
        other_path = path | opposite
        if any(core & other_path == core for core in excluded[i]):
            counts["reused"] += 1
        else:
            other, support = feasible(rows, counts)
            if other is not None:
                visit(i + 1, other, other_path)
            else:
                # The singleton rows are identical throughout this orientation.
                # Only the signed comparisons used by the certificate need recur.
                core = 0
                for j in support:
                    if j >= n_fixed:
                        core |= other_path & (3 << (2 * (j - n_fixed)))
                assert core & opposite
                excluded[i].add(core)
        rows.pop()

    visit(0, initial, 0)
    assert chosen is not None
    order = sorted(range(N), key=chosen.__getitem__, reverse=True)
    assert star_orders(EDGES[i] for i in order) == stars
    table = cert.alpha.rule(PETERSEN, chosen)
    for s, t in pairs:
        assert table[s | t] == (s if dot(cert.row(s, t, N), chosen) > 0 else t)
    return counts, chosen


def count_one(job):
    i, k, stars = job
    start = process_time()
    counts, _ = enumerate_orientation(stars, random.Random(i))
    return i, k, counts, process_time() - start


def census(reps, bins, args):
    """Enumerate an interval of canonical orders. A log can be continued from its next ID."""
    sizes = {i: k for k, ids in bins.items() for i in ids}
    lo, hi = args.orders or (0, len(reps))
    if not 0 <= lo < hi <= len(reps):
        raise ValueError(f"--orders must be a nonempty subinterval of [0, {len(reps)})")
    jobs = [(i, sizes[i], reps[i]) for i in range(lo, hi)]
    digest = sha256()
    totals = Counter()
    cpu = 0.0
    print(f"census orders=[{lo},{hi}) workers={args.jobs} highs_presolve=False", flush=True)
    print("order comparisons classes dfs_cpu_s", flush=True)
    with Pool(args.jobs) as pool:
        for i, k, result, duration in pool.imap(count_one, jobs):
            classes = result["leaves"]
            digest.update(f"{i} {k} {classes}\n".encode())
            totals.update(result)
            cpu += duration
            print(f"{i} {k} {classes} {duration:.4f}", flush=True)
    print(f"orders={hi-lo} classes={totals['leaves']} primal={totals['primal']} "
          f"farkas={totals['farkas']} reused={totals['reused']} fallback={totals['fallback']} "
          f"dfs_cpu_s={cpu:.2f} counts_sha256={digest.hexdigest()}")
    print("ALL REQUESTED ORDERS ENUMERATED")


def total_log(path):
    """Sum contiguous per-order results; a single run and concatenated ranges have the same digest."""
    rows = [line.split() for line in path.read_text().splitlines() if line[:1].isdigit()]
    assert len(rows) == 4524
    digest = sha256()
    total = 0
    cpu = Fraction(0)
    by_k = Counter()
    for i, (order, k, leaves, sec) in enumerate(rows):
        assert int(order) == i and int(leaves) > 0 and Fraction(sec) > 0
        total += int(leaves)
        by_k[k] += int(leaves)
        cpu += Fraction(sec)
        digest.update(f"{order} {k} {leaves}\n".encode())
    pilot = Path(__file__).resolve().parent / "logs" / "petersen_enum.log"
    checked = 0
    sampled, measured = Counter(), Counter()
    for line in pilot.read_text().splitlines():
        if line.startswith("k="):
            record = dict(word.split("=") for word in line.split())
            k, order, leaves = record["k"], record["order"], record["classes"]
            assert rows[int(order)][:3] == [order, k, leaves]
            checked += 1
            sampled[k] += int(leaves)
            measured[k] += int(leaves) * Fraction(record["check_cpu_s"])
    assert checked == 152 and [int(rows[i][2]) for i in (4263, 1284, 711)] == [4, 18, 45]
    print(f"verified_orders={len(rows)} generic_classes={total} labelled_tables={120*total} "
          f"pilot_matches={checked} independent_controls=3")
    print(f"sum_worker_cpu_s={float(cpu):.3f} ms_per_class={float(1000*cpu/total):.3f} "
          f"counts_sha256={digest.hexdigest()}")
    estimate = sum(by_k[k] * measured[k] / sampled[k] for k in by_k)
    print(f"projected_certificate_cpu_s={float(estimate):.1f} core_days={float(estimate/86400):.3f}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--per-bin", type=int, default=5,
                        help="uniformly sample this many star orders per bin (0 lists populations)")
    parser.add_argument("--seed", type=int, default=530)
    parser.add_argument("--comparisons", type=int, nargs="+",
                        help="restrict the calculation and projection to these comparison counts")
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--census", action="store_true", help="count every class in the requested orders")
    modes.add_argument("--faces", action="store_true", help="check the induced five-cycle obstructions")
    modes.add_argument("--total", type=Path, help="verify and total a complete per-order census log")
    parser.add_argument("--orders", type=int, nargs=2, metavar=("FIRST", "STOP"),
                        help="half-open interval of canonical order IDs for --census")
    parser.add_argument("--jobs", type=int, default=1, help="workers for --census")
    args = parser.parse_args()
    if args.per_bin < 0 or args.jobs < 1:
        parser.error("--per-bin must be nonnegative and --jobs positive")
    if (args.orders and not args.census) or (args.census and args.comparisons):
        parser.error("--orders requires --census and --comparisons is for the sampling mode")
    if args.total:
        return total_log(args.total)
    start = process_time()
    reps = orientations()
    if args.faces:
        return face_statistics(reps)
    bins = defaultdict(list)
    for i, stars in enumerate(reps):
        _, pairs, _ = comparisons(stars)
        bins[len(pairs)].append(i)
    elapsed = process_time() - start
    print(f"star_orders_mod_S5={len(reps)} rooted_orders={5*len(reps)} "
          f"labelled_orders={120*len(reps)} union_supports={len(SUPPORTS)} "
          f"setup_cpu_s={elapsed:.3f}", flush=True)
    print(f"unresolved_comparisons:counts={dict(sorted((k,len(v)) for k,v in bins.items()))}", flush=True)
    if args.census:
        return census(reps, bins, args)
    if not args.per_bin:
        return
    if args.comparisons:
        if not set(args.comparisons) <= bins.keys():
            parser.error("requested comparison count absent")
        bins = {k: bins[k] for k in sorted(set(args.comparisons))}
    print(f"seed={args.seed} per_bin={args.per_bin} highs_presolve=False", flush=True)
    r = cert.row(1, 2, N)
    control = Counter()
    assert feasible([r], control)[0] is not None
    assert feasible([r, tuple(-x for x in r)], control)[0] is None
    print(f"LP margin and Farkas controls: {dict(control)}", flush=True)
    groups = cert.split_patterns(N)
    options = largest_matchings()
    aggregate = Counter()
    projected = error_squared = projected_seconds = projected_bernstein = 0.0
    measured_dfs = measured_bernstein = 0.0
    num_orders = 0
    for k, ids in sorted(bins.items()):
        population = len(ids)
        selection = random.Random(f"orders:{args.seed}:{k}")
        selected = sorted(selection.sample(ids, min(args.per_bin, population)))
        leaves = []
        seconds = []
        cert_seconds = []
        for idx in selected:
            begin = process_time()
            counts, chosen = enumerate_orientation(reps[idx], random.Random(f"leaf:{args.seed}:{idx}"))
            duration = process_time() - begin
            begin = process_time()
            f = cert.alpha.rule(PETERSEN, chosen)
            check_table(options, f, chosen, False)
            values = cert.root_values(groups, f)
            ok, stats, grid = check_boxes(f, chosen, values, Fraction(2))
            assert ok
            check_time = process_time() - begin
            aggregate.update(counts)
            leaves.append(counts["leaves"])
            seconds.append(duration)
            cert_seconds.append(check_time)
            num_orders += 1
            print(f"k={k} order={idx} classes={leaves[-1]} primal={counts['primal']} "
                  f"farkas={counts['farkas']} reused={counts['reused']} fallback={counts['fallback']} "
                  f"dfs_cpu_s={duration:.4f} grid={grid} checked_leaves={1+stats.counts()[2]} "
                  f"depth={stats.depth} root_slack={2-Fraction(max(values),1<<N)} "
                  f"check_cpu_s={check_time:.4f}", flush=True)
        n = len(leaves)
        projected += population * sum(leaves) / n
        projected_seconds += population * sum(seconds) / n
        projected_bernstein += population * sum(c * t for c, t in zip(leaves, cert_seconds)) / n
        measured_dfs += sum(seconds)
        measured_bernstein += sum(cert_seconds)
        if population > n:
            error_squared += (population**2 * (1-n/population) * variance(leaves) / n
                              if n > 1 else float("nan"))
    print(f"enumerated_orientations={num_orders}/{sum(map(len,bins.values()))} "
          f"enumerated_classes={aggregate['leaves']} primal={aggregate['primal']} "
          f"farkas={aggregate['farkas']} reused={aggregate['reused']} fallback={aggregate['fallback']}")
    print(f"measured_dfs_cpu_s={measured_dfs:.3f} ms_per_enumerated_class="
          f"{1000*measured_dfs/aggregate['leaves']:.3f} measured_check_cpu_s={measured_bernstein:.3f} "
          f"ms_per_tested_class={1000*measured_bernstein/num_orders:.3f}")
    print(f"projected_classes={projected:.1f} estimated_sampling_se={sqrt(error_squared):.1f} "
          f"projected_enumeration_cpu_s={projected_seconds:.1f} "
          f"projected_certificate_cpu_s={projected_bernstein:.1f}")
    print("ALL SELECTED ORDERS VERIFIED")


if __name__ == "__main__":
    main()

"""Generate the S7 graphs, run the C certificate search, and check exact split sums."""
import argparse
import hashlib
import importlib.util
import itertools
import math
from pathlib import Path
import random
import subprocess
import sys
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


def graphs_by_size():
    # A shortest odd cycle is induced. Extend C7, or start with C9 itself.
    graphs = {5: [cycle(5)], 7: [cycle(7)]}
    for n in (8, 9):
        extensions = set()
        for adj in graphs[n - 1]:
            for nb in range(1 << (n - 1)):
                enlarged = [row | (((nb >> u) & 1) << (n - 1))
                            for u, row in enumerate(adj)] + [nb]
                if not short_odd_walk(enlarged):
                    extensions.add(canon(enlarged))
        if n == 9:
            extensions.add(cycle(9))
        graphs[n] = sorted(extensions)
    assert [len(graphs[n]) for n in (7, 8, 9)] == [1, 3, 22]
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


def run(binary, mode, adj, data):
    command = [str(binary), mode, str(len(adj)), *map(str, adj)]
    return subprocess.run(command, input=data, text=True, stdout=subprocess.PIPE,
                          check=True).stdout


def survey(binary, graphs):
    print("n graph6 edges aut raw_lists edge_order_orbits pattern_orbits"
          " certified_tails prefix_nodes max_B cpu_s", flush=True)
    for n, group in graphs.items():
        for adj in group:
            m = len(edges(adj))
            reps, aut, edge_action = pattern_orbits(adj)
            data = "".join(f"{i} {top}\n" for i, top in reps)
            result = dict(field.split("=") for field in
                          run(binary, "survey", adj, data).split())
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
            assert maximum == disjoint_max == (Fraction(9, 4) if n == 5 else 2)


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


def crosscheck(binary, graphs, args):
    reference = None
    if args.reference:
        spec = importlib.util.spec_from_file_location("reference_alpha2", args.reference)
        reference = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(reference)
        for n in (7, 8, 9):
            from_ref = [g for g in reference.tf_graphs(n)
                        if not reference.bipartite(g) and reference.odd_girth(g) >= 7]
            assert from_ref == graphs[n]
        print("alpha2_check.py generator agrees graph by graph for n=7,8,9.", flush=True)
    source = "alpha2_check.py rule_from_orders/pivots" if reference else "direct priority rule"
    print(f"Rule source: {source}; seed={args.seed}; random rules/graph={args.rules}", flush=True)
    digest = hashlib.sha256()
    count = patterns = 0
    for n, group in graphs.items():
        for gi, adj in enumerate(group):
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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("survey", "crosscheck"))
    parser.add_argument("binary", type=Path, help="compiled s7_graphs.c executable")
    parser.add_argument("--reference", type=Path, help="path to alpha2_check.py")
    parser.add_argument("--rules", type=int, default=100)
    parser.add_argument("--seed", type=int, default=530)
    args = parser.parse_args()
    assert args.rules >= 1
    graphs = graphs_by_size()
    print("Core augmentation: 1 graph at 7, 3 at 8, 22 at 9 (including C9); C5 control.",
          flush=True)
    if args.mode == "survey":
        survey(args.binary.resolve(), graphs)
    else:
        crosscheck(args.binary.resolve(), graphs, args)
    print("rc=0", flush=True)


if __name__ == "__main__":
    main()

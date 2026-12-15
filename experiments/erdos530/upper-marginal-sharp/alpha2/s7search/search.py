#!/usr/bin/env python3
"""Search edge-priority lists on odd cycles and replay the small-cycle controls."""

import argparse
import ctypes
import hashlib
import importlib.util
import itertools
import os
import random
import shlex
import struct
import subprocess
import tempfile
import time
from collections import Counter
from contextlib import contextmanager
from fractions import Fraction
from pathlib import Path
from typing import NamedTuple

HERE = Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("run without -O so that the verification assertions execute")


class Score(NamedTuple):
    peak: int
    runner: int
    count: int
    witness: int

    def key(self, objective):
        if objective == "multiplicity":
            return self.peak, self.count, self.runner
        return self.peak, self.runner, self.count


@contextmanager
def evaluator():
    with tempfile.TemporaryDirectory(prefix="s7-search-") as tmp:
        library = Path(tmp) / "score.so"
        subprocess.run([*shlex.split(os.environ.get("CC", "cc")), "-std=c11", "-O3",
                        "-march=native", "-Wall", "-Wextra", "-Werror", "-fPIC", "-shared",
                        str(HERE / "score.c"), "-o", str(library)], check=True)
        score = ctypes.CDLL(str(library)).s7_score
        integer = ctypes.c_int
        pointer = ctypes.POINTER(integer)
        score.argtypes = [integer, pointer, pointer, integer, integer, pointer, pointer]
        score.restype = integer

        def evaluate(edges, vertices=None, *, off_top=True, residual=False, profile=False):
            n = len(edges)
            if not 5 <= n <= 15 or (vertices is not None and len(vertices) != n):
                raise ValueError("unsupported cycle or priority-list length")
            order = integer * n
            vs = None if vertices is None else order(*vertices)
            totals = (integer * (1 << n))() if profile else None
            result = (integer * 4)()
            if score(n, order(*edges), vs, off_top, residual, totals, result) != 0:
                raise ValueError("expected an odd cycle and permutations, with edge 0 first in restricted mode")
            summary = Score(*result)
            return (summary, list(totals)) if profile else summary

        yield evaluate


def definition_tables(edges, vertices):
    """First eligible structure on Y, and pv(Y) directly from the vertex definition."""
    n = len(edges)
    if sorted(edges) != list(range(n)) or sorted(vertices) != list(range(n)):
        raise ValueError("each priority list must be a permutation")
    choices = [(1 << j) | (1 << ((j + 1) % n)) for j in edges] + [1 << v for v in vertices]
    winner = [next((item for item in choices if item & y == item), 0) for y in range(1 << n)]
    pv = [sum((1 << v) & winner[y | (1 << v)] for v in range(n)) for y in range(1 << n)]
    return winner, pv


def definition_sums(n, both, winner, pv):
    """Unpaired full-support splits at I=both, with all terms computed from the two copies."""
    full = (1 << n) - 1
    diff = full ^ both
    actual = bound = 0
    s = diff
    while True:
        x, y = both | s, full ^ s
        k = (pv[x] & pv[y]).bit_count()
        if winner[y].bit_count() < 2:
            x, y = y, x
        term = k
        if winner[x].bit_count() < 2:
            assert winner[y].bit_count() == 2
            term = int(bool(x & pv[y])) + (winner[y] & ~x).bit_count()
        assert k <= term
        actual += k
        bound += term
        if not s:
            return actual, bound
        s = (s - 1) & diff


def actual_value(edges, vertices, both):
    n = len(edges)
    if not 5 <= n <= 15 or n % 2 == 0 or not 0 <= both < 1 << n:
        raise ValueError("expected an odd cycle in 5..15 and a vertex mask in it")
    actual, bound = definition_sums(n, both, *definition_tables(edges, vertices))
    denominator = 1 << (n - both.bit_count())
    return Fraction(actual, denominator), Fraction(bound, denominator)


def load_reference(path):
    spec = importlib.util.spec_from_file_location("alpha2_reference", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def check(evaluate, reference, seed, eleven):
    for n, target in ((5, Fraction(9, 4)), (7, 2), (9, 2)):
        all_peak = restricted_peak = residual_peak = count = 0
        for tail in itertools.permutations(range(1, n)):
            edges = (0, *tail)
            all_peak = max(all_peak, evaluate(edges, off_top=False).peak)
            restricted_peak = max(restricted_peak, evaluate(edges).peak)
            residual_peak = max(residual_peak, evaluate(edges, residual=True).peak)
            count += 1
        assert Fraction(all_peak, 1 << n) == Fraction(restricted_peak, 1 << n) == target
        print(f"C{n} exhaustive: {count} edge lists, all-I and off-top maxima both {target}")
        print(f"  maximum after the two pattern reductions = {Fraction(residual_peak, 1 << n)}")

    if eleven:
        n = 11
        best = None
        for distance in range(1, 6):
            rest = [e for e in range(1, n) if e != distance]
            peak = -1
            count = 0
            for tail in itertools.permutations(rest):
                order = (0, distance, *tail)
                value = evaluate(order, residual=True)
                peak = max(peak, value.peak)
                if best is None or value.peak > best[0]:
                    best = value.peak, order, value.witness
                count += 1
            assert count == 362880
            print(f"C11 d={distance}: {count} lists up to reflection, max U={Fraction(peak, 1 << n)}", flush=True)
        peak, order, both = best
        actual, bound = actual_value(order, tuple(range(n)), both)
        assert bound == Fraction(peak, 1 << n)
        print(f"C11 residual exhaustive: 1814400 lists, max U={bound} "
              f"edges={order} I={both:#x} actual with increasing vertices={actual}")

    best = None
    for tail in itertools.permutations(range(1, 5)):
        edges = (0, *tail)
        for vertices in itertools.permutations(range(5)):
            result = evaluate(edges, vertices, off_top=False)
            if best is None or result.peak > best[0]:
                best = result.peak, edges, vertices, result.witness
    peak, edges, vertices, both = best
    actual, bound = actual_value(edges, vertices, both)
    assert actual == Fraction(peak, 32) == Fraction(17, 8)
    print(f"C5 exact: 2880 edge/vertex lists, max={actual} bound={bound} "
          f"edges={edges} vertices={vertices} I={both:#x}")

    alpha2 = load_reference(reference) if reference else None
    n = 9
    adj = tuple((1 << ((v - 1) % n)) | (1 << ((v + 1) % n)) for v in range(n))
    rng = random.Random(seed)
    digest = hashlib.sha256()
    for _ in range(128):
        edges = (0, *rng.sample(range(1, n), n - 1))
        vertices = rng.sample(range(n), n)
        winner, pv = definition_tables(edges, vertices)
        exact, sums = evaluate(edges, vertices, off_top=False, profile=True)
        digest.update(struct.pack("<512H", *sums))
        _, bounds = evaluate(edges, off_top=False, profile=True)
        restricted_score, restricted = evaluate(edges, profile=True)
        focused_score, focused = evaluate(edges, residual=True, profile=True)
        edge_masks = [(1 << j) | (1 << ((j + 1) % n)) for j in edges]
        flanks = (1 << 2) | (1 << (n - 1))
        flanks_first = set(edges[1:3]) == {1, n - 1}
        restricted_values, focused_values = {}, {}
        if alpha2:
            pairs = [(e, (e + 1) % n) for e in edges]
            ref_winner = alpha2.rule_from_orders(adj, pairs, vertices)
            ref_pv = alpha2.pivots(n, ref_winner)
            assert (winner, pv) == (ref_winner, ref_pv)
            assert alpha2.full_support_max(n, ref_pv) == (Fraction(exact.peak, 1 << n), exact.witness)
            reference_sums = [0] * (1 << n)
            for s in range(1 << n):
                other = ((1 << n) - 1) ^ s
                both = other
                while True:
                    reference_sums[both] += alpha2.PC[ref_pv[both | s] & ref_pv[other]]
                    if not both:
                        break
                    both = (both - 1) & other
            assert sums == reference_sums
        for both in range(1 << n):
            assert definition_sums(n, both, winner, pv) == (sums[both], bounds[both])
            if not both & 3:
                assert restricted[both] == bounds[both]
                restricted_values[both] = bounds[both] << both.bit_count()
            tight = flanks_first and not both & 3 and both & flanks == flanks
            if tight:
                assert bounds[both] == sums[both] == 2 << (n - both.bit_count())
            if not tight and all(winner[both | edge] == edge for edge in edge_masks):
                assert not both & 3 and focused[both] == bounds[both]
                focused_values[both] = bounds[both] << both.bit_count()
            else:
                assert focused[both] == 0
                assert sums[both] <= 2 << (n - both.bit_count())
        for reported, values in ((restricted_score, restricted_values), (focused_score, focused_values)):
            levels = sorted(set(values.values()), reverse=True)
            ties = [mask for mask, value in values.items() if value == levels[0]]
            assert reported == Score(levels[0], levels[1] if len(levels) > 1 else -1, len(ties), min(ties))
    print(f"C9: 128 seeded random edge/vertex lists, all 512 exact and bound sums per list; seed={seed}")
    if seed == 530:
        # Raw sums from alpha2_check.py at 178f803e, also usable without that checkout.
        assert digest.hexdigest() == "dd1148ae2a0932da9f6c4f759f5ddc1090706cc6acfed34a596a8158b023d7ed"
    print(f"C9 exact raw sums (128 x 512, little-endian uint16) SHA-256={digest.hexdigest()}")
    if alpha2:
        print("alpha2_check.py: all selection/pivot tables, 65536 raw sums and 128 maximizing values/masks agree")
    print("C9: edge dominance, forced equality, omitted-pattern bound, runner-up, ties and witnesses all agree")
    for n in (13, 15):
        full = (1 << n) - 1
        for _ in range(8):
            edges = (0, *rng.sample(range(1, n), n - 1))
            vertices = rng.sample(range(n), n)
            exact, sums = evaluate(edges, vertices, profile=True)
            envelope, bounds = evaluate(edges, profile=True)
            focused = evaluate(edges, residual=True)
            winner, pv = definition_tables(edges, vertices)
            for both in (0, full ^ 3, rng.randrange(1 << (n - 2)) << 2,
                         exact.witness, envelope.witness, focused.witness):
                assert definition_sums(n, both, winner, pv) == (sums[both], bounds[both])
        print(f"C{n}: 8 random rules, long-cycle split sums checked in Python at six masks per rule")
    print("PASS", flush=True)


def insertion(order, i, j):
    result = list(order)
    result.insert(j, result.pop(i))
    return tuple(result)


def transposition(order, i, j):
    result = list(order)
    result[i], result[j] = result[j], result[i]
    return tuple(result)


def neighbors(order, first_mutable):
    """Distinct transpositions and directed insertions below the first edge."""
    moves = {}
    for i in range(first_mutable, len(order)):
        for j in range(first_mutable, len(order)):
            if i != j:
                moves[insertion(order, i, j)] = None
            if i < j:
                moves[transposition(order, i, j)] = None
    return list(moves)


def lifted_start(n, evaluate, rng):
    """Preserve a measured tight C11 seed's relative edge order after subdividing edge 10."""
    trials = 0
    while True:
        seed = (0, 1, *rng.sample(range(2, 11), 9))
        trials += 1
        if evaluate(seed).peak == 2 << 11:
            break
    start = list(seed)
    for edge in range(11, n):
        start.insert(rng.randrange(2, len(start) + 1), edge)
    if rng.randrange(2):
        start = [(-j) % n for j in start]  # reflect about the middle of edge 0
    return tuple(start), trials


def search(evaluate, n, restarts, per_distance, steps, seed, residual):
    rng = random.Random(seed)
    cache = {}
    by_distance = {}
    terminals = Counter()
    visited = seed_trials = 0
    best_order = None
    start_cpu = time.process_time()
    metric = "U" if residual else "F"
    if residual:
        print("U restricts the envelope to intersections left by edge deletion and forced equality.")
    print(f"C{n} seed={seed} free restarts={restarts} fixed restarts/distance={per_distance} "
          f"stochastic moves/restart={steps}", flush=True)

    def score(order):
        nonlocal visited, best_order
        visited += 1
        if order not in cache:
            value = cache[order] = evaluate(order, residual=residual)
            distance = min(order[1], n - order[1])
            count, peak = by_distance.get(distance, (0, 0))
            by_distance[distance] = count + 1, max(peak, value.peak)
            if best_order is None or value.key("runner") > cache[best_order].key("runner"):
                best_order = order
            if value.peak > 2 << n:
                print(f"envelope above 2: edges={order} I={value.witness:#x} "
                      f"{metric}={Fraction(value.peak, 1 << n)}", flush=True)
        return cache[order]

    jobs = [(0, i) for i in range(restarts)]
    jobs.extend((d, i) for d in range(1, n // 2 + 1) for i in range(per_distance))
    for restart, (distance, index) in enumerate(jobs):
        first_mutable = 2 if distance else 1
        if distance:
            tail = [e for e in range(1, n) if e != distance]
            order = (0, distance, *rng.sample(tail, len(tail)))
            kind = f"fixed-{distance}"
        elif index % 2:
            order, trials = lifted_start(n, evaluate, rng)
            kind = "C11"
            seed_trials += trials
        else:
            order = (0, *rng.sample(range(1, n), n - 1))
            kind = "uniform"
        objective = "runner" if (index // 2) % 2 == 0 else "multiplicity"
        current = score(order)
        for step in range(steps):
            i, j = rng.sample(range(first_mutable, n), 2)
            move = insertion if rng.randrange(2) else transposition
            candidate = move(order, i, j)
            value = score(candidate)
            # Equal moves explore plateaus. The first half occasionally crosses a valley.
            if value.key(objective) >= current.key(objective) or (2 * step < steps and rng.randrange(8) == 0):
                order, current = candidate, value

        ascents = 0
        while True:
            options = neighbors(order, first_mutable)
            rng.shuffle(options)
            candidate = max(options, key=lambda o: score(o).key(objective))
            value = cache[candidate]
            if value.key(objective) <= current.key(objective):
                break
            order, current = candidate, value
            ascents += 1
        peak = Fraction(current.peak, 1 << n)
        runner = Fraction(current.runner, 1 << n)
        terminals[distance, objective, peak, runner, current.count] += 1
        print(f"restart={restart + 1} start={kind} objective={objective} ascents={ascents} "
              f"{metric}={peak} next={runner if runner >= 0 else 'none'} multiplicity={current.count}", flush=True)

    print(f"terminal local maxima (fixed distance or 0 for free, objective, {metric}, next distinct average, multiplicity):")
    for (distance, objective, peak, runner, ties), count in sorted(terminals.items()):
        print(" ", distance, objective, peak, runner if runner >= 0 else "none", ties, ":", count)
    print(f"second-edge distance, distinct lists evaluated, largest {metric}:")
    for d, (count, peak) in sorted(by_distance.items()):
        print(" ", d, count, Fraction(peak, 1 << n))
    best = cache[best_order]
    vertices = tuple(range(n))
    actual, bound = actual_value(best_order, vertices, best.witness)
    assert bound == Fraction(best.peak, 1 << n)
    runner = Fraction(best.runner, 1 << n)
    print(f"best {metric}={bound} edges={best_order} I={best.witness:#x} "
          f"next={runner if runner >= 0 else 'none'} multiplicity={best.count}")
    print(f"actual |K| average={actual} at that I with vertex order={vertices}")
    print(f"distinct C{n} evaluations={len(cache)} requests={visited} C11 seed evaluations={seed_trials}")
    print(f"search CPU seconds={time.process_time() - start_cpu:.3f}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    cmd = parser.add_subparsers(dest="command", required=True)
    controls = cmd.add_parser("check", help="exhaust small cycles and check exact split sums")
    sibling = HERE.parent / "alpha2_check.py"
    controls.add_argument("--reference", type=Path, default=sibling if sibling.is_file() else None,
                          help="path to alpha2_check.py for the independent cross-check")
    controls.add_argument("--seed", type=int, default=530)
    controls.add_argument("--eleven", action="store_true",
                          help="also exhaust the reduced objective on C11 up to reflection")
    run = cmd.add_parser("search", help="run seeded local search and certify each terminal neighborhood")
    run.add_argument("n", type=int, choices=(13, 15))
    run.add_argument("--restarts", type=int, required=True)
    run.add_argument("--per-distance", type=int, default=0,
                     help="additional restarts at each fixed second edge d = 1,...,(n-1)/2")
    run.add_argument("--steps", type=int, default=96)
    run.add_argument("--seed", type=int, default=530)
    run.add_argument("--residual", action="store_true",
                     help="target intersections left by edge deletion and forced equality")
    witness = cmd.add_parser("witness", help="recompute one explicit rule in standard-library Python")
    witness.add_argument("--edges", required=True, type=lambda s: tuple(map(int, s.split(","))))
    witness.add_argument("--vertices", required=True, type=lambda s: tuple(map(int, s.split(","))))
    witness.add_argument("--intersection", required=True, type=lambda s: int(s, 0))
    args = parser.parse_args()
    if args.command == "witness":
        actual, bound = actual_value(args.edges, args.vertices, args.intersection)
        print(f"actual={actual} bound={bound}")
        return
    with evaluator() as evaluate:
        if args.command == "check":
            check(evaluate, args.reference, args.seed, args.eleven)
        elif args.restarts > 0 and args.per_distance >= 0 and args.steps >= 0:
            search(evaluate, args.n, args.restarts, args.per_distance, args.steps, args.seed, args.residual)
        else:
            parser.error("restarts must be positive; per-distance and steps must be nonnegative")


if __name__ == "__main__":
    main()

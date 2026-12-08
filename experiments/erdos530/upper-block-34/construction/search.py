"""Find six-type integer block systems with prescribed type counts using CaDiCaL."""

import argparse
from collections import defaultdict
from itertools import combinations, combinations_with_replacement, permutations
from pathlib import Path
import random
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "four-column"))
from profile_certificate import TYPES


def forbidden(width, domains):
    """Return the fibre supports of compatible equal-sum collisions (doubles included)."""
    owners = {column + block * width: 1 + p * width + column
              for p, columns in enumerate(domains) for column in columns for block in TYPES[p]}
    buckets = defaultdict(list)
    for a, b in combinations_with_replacement(sorted(owners), 2):
        f, g = owners[a], owners[b]
        if a == b or f != g:
            buckets[a + b].append(frozenset([f, g]))
    # Distinct pairs of the same sum cannot share a physical site. Sharing a
    # fibre would therefore require two different choices in that fibre.
    clauses = set()
    for pairs in buckets.values():
        for first, second in combinations(pairs, 2):
            if first.isdisjoint(second):
                clauses.add(tuple(sorted(-v for v in first | second)))
    return clauses


def quota_clauses(variables, target, first_unused):
    """A sequential counter forcing at least target of variables to be true."""
    clauses = []
    previous = {}
    for i, variable in enumerate(variables, start=1):
        current = {}
        for j in range(1, min(i, target) + 1):
            count = first_unused
            first_unused += 1
            current[j] = count
            old = [previous[j]] if j in previous else []
            clauses.append([-count, variable, *old])
            if j > 1:
                clauses.append([-count, previous[j - 1], *old])
        previous = current
    if target:
        clauses.append([previous[target]])
    return clauses, first_unused


def repeated_cyclic_gaps(width, domains):
    buckets = defaultdict(list)
    for p, domain in enumerate(domains):
        for x, y in permutations(domain, 2):
            buckets[(x - y) % width].append({1 + p * width + x, 1 + p * width + y})
    return {tuple(sorted(-v for v in left | right)) for pairs in buckets.values()
            for left, right in combinations(pairs, 2)}


def solve(width, targets, domains, seconds, cyclic_gaps):
    conflicts = forbidden(width, domains)
    if cyclic_gaps:
        conflicts.update(repeated_cyclic_gaps(width, domains))
    constraints = sorted(conflicts)
    next_var = 6 * width + 1
    for p, (domain, target) in enumerate(zip(domains, targets)):
        vs = [1 + p * width + x for x in domain]
        extra, next_var = quota_clauses(vs, target, next_var)
        constraints.extend(extra)
    with TemporaryDirectory() as temp:
        cnf = Path(temp) / "six_types.cnf"
        with cnf.open("w") as out:
            print("p cnf", next_var - 1, len(constraints), file=out)
            for clause in constraints:
                print(*clause, 0, file=out)
        proc = subprocess.run(["cadical", "-q", "-t", str(seconds), str(cnf)],
                              capture_output=True, text=True, check=False)
    if proc.returncode == 20:
        return "UNSAT", None
    if proc.returncode == 0:
        return "UNKNOWN", None
    if proc.returncode != 10:
        raise RuntimeError(f"cadical exit {proc.returncode}: {proc.stderr} {proc.stdout[-400:]}")
    model = {int(v) for line in proc.stdout.splitlines() if line.startswith("v ")
             for v in line.split()[1:]}
    chosen = [[x for x in domain if 1 + p * width + x in model]
              for p, domain in enumerate(domains)]
    assert all(len(xs) >= k for xs, k in zip(chosen, targets))
    return "SAT", [xs[:k] for xs, k in zip(chosen, targets)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("width", type=int)
    parser.add_argument("counts", help="six comma-separated counts, in type order 04,15,2,3,6,7")
    parser.add_argument("--pool", type=int, help="number of candidate columns per type; default: full width")
    parser.add_argument("--seed", type=int, default=0)
    parser.add_argument("--attempts", type=int, default=1)
    parser.add_argument("--seconds", type=int, default=30, help="solver limit per pool")
    parser.add_argument("--cyclic-gaps", action="store_true",
                        help="also require all directed within-type gaps to be distinct modulo the width")
    args = parser.parse_args()
    counts = [int(v) for v in args.counts.split(",")]
    pool = args.width if args.pool is None else args.pool
    if (len(counts) != len(TYPES) or args.width < 1 or not 1 <= pool <= args.width
            or not all(0 <= x <= pool for x in counts) or min(args.attempts, args.seconds) < 1):
        parser.error("invalid width, counts, pool or search limits")
    for attempt in range(args.attempts):
        rng = random.Random(args.seed + attempt)
        domains = [sorted(rng.sample(range(args.width), pool)) for _ in TYPES]
        status, witness = solve(args.width, counts, domains, args.seconds, args.cyclic_gaps)
        print(f"L={args.width} pool={pool} seed={args.seed + attempt} {status}",
              witness if witness is not None else "", flush=True)
        if witness is not None or pool == args.width:
            break


if __name__ == "__main__":
    main()

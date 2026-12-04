"""Host schedules, constructive lower witnesses and reproducible one-point swaps."""
from functools import lru_cache
from itertools import accumulate, combinations_with_replacement
import json
from math import gcd, isqrt, prod
from operator import mul
import random
import subprocess
import sys

from certificates import HERE, bits, box_points, exact, members

BOXES = {
    24: ((4, 6), (2, 3, 4)),
    36: ((6, 6), (3, 3, 4)),
    56: ((7, 8), (2, 4, 7)),
    128: ((8, 16), (4, 4, 8)),
    216: ((12, 18), (6, 6, 6)),
    252: ((14, 18), (6, 6, 7)),
    300: ((15, 20), (5, 6, 10)),
}
EXPERIMENTS = HERE.parents[1]


@lru_cache(maxsize=1)
def seeds():
    # Reuse the accepted finite-field constructors and ordinary ruler data.
    sys.path.insert(0, str(EXPERIMENTS / "erdos30/b3_slack"))
    from constructions import PUBLISHED, bose, ruzsa, singer

    ordinary = {tuple(row) for row in PUBLISHED}
    cyclic = []
    output = subprocess.check_output([sys.executable, EXPERIMENTS / "mgr16/seeds.py"], text=True)
    for line in output.splitlines():
        modulus, size, *marks = map(int, line.split())
        assert len(marks) == size
        if modulus:
            cyclic.append((modulus, marks))
        else:
            ordinary.add(tuple(marks))
    for p in (5, 7, 11, 13, 23):
        cyclic.extend(f(p) for f in (singer, bose, ruzsa))
    for line in (HERE.parent / "other_side/results.jsonl").read_text().splitlines():
        row = json.loads(line)
        if row["family"] == "interval" and row["witness"]:
            marks = sorted(row["witness"])
            ordinary.add(tuple(x - marks[0] for x in marks))
    return sorted(ordinary), sorted(cyclic)


def multipliers(modulus, limit):
    units = [a for a in range(1, modulus) if gcd(a, modulus) == 1]
    count = min(len(units), limit)
    return [units[i * len(units) // count] for i in range(count)]


def extend(seed, order):
    chosen = list(seed)
    sums = {x + y for x, y in combinations_with_replacement(chosen, 2)}
    for x in order:
        if 2 * x in sums or any(x + y in sums for y in chosen):
            continue
        sums.update(x + y for y in chosen)
        sums.add(2 * x)
        chosen.append(x)
    return sorted(chosen)


def constructive(host, initial=()):
    ordinary, cyclic = seeds()
    host_mask = bits(host)
    best = list(initial)
    for marks in ordinary:
        for orientation in (marks, tuple(marks[-1] - x for x in reversed(marks))):
            template = bits(orientation)
            for offset in range(host[0] - marks[-1], host[-1] + 1):
                shifted = template << offset if offset >= 0 else template >> -offset
                matched = host_mask & shifted
                if matched.bit_count() > len(best):
                    best = list(members(matched))
    for modulus, marks in cyclic:
        if not len(host) // 2 <= modulus <= 3 * len(host):
            continue
        reps = {}
        for x in host:
            reps.setdefault(x % modulus, x)
        occupied = bits(reps)
        for unit in multipliers(modulus, 32):
            template = bits(unit * x % modulus for x in marks)
            twice = template | template << modulus
            for offset in range(modulus):
                matched = occupied & (twice >> offset)
                if matched.bit_count() > len(best):
                    best = sorted(reps[r] for r in members(matched))

    rng = random.Random(530 + 17 * len(host))
    seeded = best
    for i in range(80):
        order = host.copy()
        rng.shuffle(order)
        trial = extend(seeded if i % 2 == 0 else [], order)
        if len(trial) > len(best):
            best = trial
    current = best
    for i in range(240):
        if i % 40 == 0:
            current = best
        keep = rng.sample(current, max(0, len(current) - 2 - i % 4))
        order = host.copy()
        rng.shuffle(order)
        trial = extend(keep, order)
        if len(trial) >= len(current):
            current = trial
        if len(trial) > len(best):
            best = trial
    return best


@lru_cache(maxsize=None)
def swap_bank(n, ambient):
    """A fixed family of translated templates for cheaply scoring all neighbors."""
    ordinary, cyclic = seeds()
    shapes = set()

    def add_windows(marks):
        for i, first in enumerate(marks):
            shape = tuple(x - first for x in marks[i:] if x - first < ambient)
            if len(shape) >= 4:
                shapes.add(shape)

    for marks in ordinary:
        add_windows(marks)
        add_windows(sorted(marks[-1] - x for x in marks))
    for modulus, marks in cyclic:
        if n // 2 <= modulus <= 2 * n:
            for unit in multipliers(modulus, 8):
                image = [unit * x % modulus for x in marks]
                for start in image:
                    shape = tuple(sorted((x - start) % modulus for x in image
                                         if (x - start) % modulus < ambient))
                    if len(shape) >= 4:
                        shapes.add(shape)
    best_shapes = sorted(shapes, key=lambda s: (-len(s), s[-1], s))[:64]
    return sorted({bits(shape) << t for shape in best_shapes
                   for t in range(ambient - shape[-1])})


def exact_swaps(n, binaries):
    ambient = n + (n + 11) // 12
    pool = set(range(ambient))
    rng = random.Random(530_000 + n)
    current = list(range(n))
    witness, initial, _ = exact(current, "integer", binaries)
    trials = []
    for _ in range(48):
        remove = rng.choice(witness)
        insert = rng.choice(sorted(pool.difference(current)))
        neighbor = sorted((set(current) - {remove}) | {insert})
        marks, size, proof = exact(neighbor, "integer", binaries)
        trials.append([remove, insert, marks, proof["nodes"]])
        if size <= len(witness):
            current, witness = neighbor, marks
    return current, {"method": "exact", "ambient": ambient, "initial": initial,
                     "final": len(witness), "trials": trials}


def swap_search(n):
    ambient = n + (n + 11) // 12
    patterns = swap_bank(n, ambient)
    pool = (1 << ambient) - 1
    current = (1 << n) - 1
    rng = random.Random(530_000 + n)

    def score(host):
        counts = [(p & host).bit_count() for p in patterns]
        peak = max(counts)
        return [peak, counts.count(peak), counts.count(peak - 1)]

    initial = current_score = score(current)
    trials = []
    for _ in range(48):
        peaks = [p for p in patterns if (p & current).bit_count() == current_score[0]]
        remove = rng.choice(list(members(rng.choice(peaks) & current)))
        insert = rng.choice(list(members(pool ^ current)))
        neighbor = current ^ (1 << remove) ^ (1 << insert)
        trial_score = score(neighbor)
        trials.append([remove, insert, *trial_score])
        if trial_score <= current_score:
            current, current_score = neighbor, trial_score
    probe_upper = (1 + isqrt(1 + 8 * (ambient - 1))) // 2
    return list(members(current)), {"method": "templates", "ambient": ambient,
                                   "bank": len(patterns), "probe_upper": probe_upper,
                                   "initial": initial, "final": current_score, "trials": trials}


def survey(n, binaries):
    yield "interval", "interval", list(range(n)), None, None
    for dims in BOXES[n]:
        assert prod(dims) == n
        strides = tuple(accumulate((2 * d - 1 for d in dims[:-1]), mul, initial=1))
        label = "x".join(map(str, dims))
        yield f"box{len(dims)}", label, sorted(box_points(dims, strides)), (dims, strides), None
    split = n // 2
    yield "AP union", "two-blocks", list(range(split)) + list(range(split + n // 3, n + n // 3)), None, None
    yield "AP union", "steps-1-2", list(range(split)) + [split + 2*i for i in range(n-split)], None, None
    for percent in (1, 10, 25, 50):
        m = (100 * n + 99 - percent) // (100 - percent)
        for replicate in (0, 1):
            seed = n * 100_000 + percent * 100 + replicate
            host = sorted(random.Random(seed).sample(range(m), n))
            yield f"delete {percent}%", f"p{percent}-{replicate}", host, None, None
    host, search = exact_swaps(n, binaries) if n <= 56 else swap_search(n)
    yield "swaps", "swap-48", host, None, search

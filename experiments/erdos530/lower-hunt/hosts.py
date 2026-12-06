"""Integer hosts, sum-preserving coordinates, and the fixed search grid."""

from dataclasses import dataclass, field
from functools import lru_cache
from math import gcd, isqrt, lcm
from pathlib import Path
from random import Random
from runpy import run_path


HERE = Path(__file__).resolve().parent
prior = run_path(str(HERE.parent / "lower-low-energy" / "check_differences.py"))
is_sidon = prior["is_sidon"]
ruzsa = lru_cache(maxsize=None)(prior["ruzsa"])


def next_prime(n):
    n = max(n, 3)
    while any(n % k == 0 for k in range(2, isqrt(n) + 1)):
        n += 1
    return n


def ceil_sqrt(n):
    return isqrt(n - 1) + 1


def search_primes(n):
    return sorted({next_prime(ceil_sqrt((a*n+b-1)//b))
                   for a, b in [(3, 4), (1, 1), (3, 2), (2, 1)]})


@dataclass
class Host:
    name: str
    points: tuple
    parameters: dict
    chart: dict = field(default_factory=dict)
    planted_sidon: tuple = ()

    def integer_model(self):
        """The gap bands in a resonant host stay disjoint at stride 2w."""
        if self.name.startswith("resonant-"):
            w = self.parameters["width"]
            return tuple(j + 2*w*y for j, y in (self.chart[a] for a in self.points))
        return self.points


def sample_space(family, n):
    volume = isqrt(isqrt(n**5))
    if family == "rigid":
        h = isqrt(volume)
        ambient = range(h*h + 1)
        plant = set(range(h + 1)) | {h*i for i in range(h + 1)}
        parameters = {"h": h}
    elif family in ("axes", "box"):
        k = max(3, (ceil_sqrt(n) + 1) // 2)
        length = (volume + k - 1) // k
        ambient = [x + 2*k*y for y in range(length) for x in range(k)]
        plant = (set(range(k)) | {2*k*y for y in range(length)}
                 if family == "axes" else set())
        parameters = {"k": k, "length": length}
    elif family == "resonant":
        # The linear cap gives a visible obstruction already at the finite sizes.
        # The sublinear width also rules out uncapped lifts at the prime scale.
        width = max(2, min(n // 64, isqrt(isqrt(isqrt(n**7))) // 16))
        rows = (volume + width - 1) // width
        qmax = max(search_primes(n))
        stride = lcm(*(q*(q-1) for q in range(3, qmax + 1) if next_prime(q) == q))
        assert stride >= 2*width
        # The small rectangle and the coarse grid generate every point as a sum.
        u, v = isqrt(width-1), isqrt(rows-1)
        plant = {j + stride*y for j in range(u + 1) for y in range(v + 1)}
        plant |= {j + stride*y for j in range(0, width, u) for y in range(0, rows, v)}
        ambient = [j + stride*y for y in range(rows) for j in range(width)]
        parameters = dict(width=width, rows=rows, qmax=qmax, stride=stride)
    else:
        raise ValueError(family)
    pool = [a for a in ambient if a not in plant]
    return plant, pool, parameters


def sample_host(family, n, seed, *, mask=None):
    plant, pool, parameters = sample_space(family, n)
    if mask is None:
        body = Random(seed).sample(pool, n - len(plant))
        parameters["seed"] = seed
        suffix = str(seed)
    else:
        body = [a for i, a in enumerate(pool) if (mask >> i) & 1]
        assert len(body) == n - len(plant)
        parameters["mask"] = mask
        suffix = "min"
    points = tuple(sorted(plant | set(body)))
    chart = {}
    if family != "rigid":
        stride = parameters["stride"] if family == "resonant" else 2*parameters["k"]
        chart = {a: (a % stride, a // stride) for a in points}
    return Host(f"{family}-{n}-{suffix}", points, parameters, chart)


def bohr_host(target, seed):
    prime = next_prime(isqrt(isqrt(target**5)))
    frequency = Random(seed).randrange(2, (prime - 1) // 2)
    def centered(x):
        return (x + prime // 2) % prime - prime // 2
    coords = {x: (centered(x), centered(frequency*x)) for x in range(prime)}
    radii = {x: max(map(abs, pair)) for x, pair in coords.items()}
    radius = sorted(radii.values())[target - 1]
    points = tuple(x for x in coords if radii[x] <= radius)
    chart = {x: coords[x] for x in points} if 4*radius < prime else {}
    return Host(f"bohr-{target}-{seed}", points,
                dict(P=prime, frequency=frequency, radius=radius, seed=seed), chart)


def dilate_host(q, seed):
    template, m = ruzsa(q)
    copies = 1
    while (copies + 1)**5 <= q**3:
        copies += 1
    rng = Random(seed)
    units = [a for a in range(1, m) if gcd(a, m) == 1]
    maps = [(rng.choice(units), rng.randrange(m)) for _ in range(copies)]
    sets = [tuple(sorted((u*x + v) % m for x in template)) for u, v in maps]
    points = tuple(sorted(set().union(*sets)))
    return Host(f"dilates-{q}-{seed}", points, dict(q=q, maps=maps, seed=seed),
                planted_sidon=sets[0])


def rows_host(k, length):
    template, _ = ruzsa(next_prime(k + 1))
    chart = {2*length*t + j: (i, j)
             for i, t in enumerate(template[:k]) for j in range(length)}
    return Host(f"rows-{k}-{length}", tuple(sorted(chart)), dict(k=k, length=length),
                chart, tuple(2*length*t for t in template[:k]))


# Least numeric pool mask attaining each census minimum, checked by census.py.
MINIMIZERS = [("rigid", 16, 63), ("axes", 16, 7), ("resonant", 20, 48)]


def small_hosts():
    for family in ["rigid", "axes", "box"]:
        for n, seed in [(16, 530), (24, 530), (24, 531), (32, 530)]:
            yield sample_host(family, n, seed)
    for target in [16, 24, 32]:
        yield bohr_host(target, 530)
    for q in [7, 11, 13]:
        yield dilate_host(q, 530)
    for k, length in [(6, 3), (8, 3), (3, 9), (4, 8)]:
        yield rows_host(k, length)
    for n in [24, 32]:
        yield sample_host("resonant", n, 530)
    for family, n, mask in MINIMIZERS:
        yield sample_host(family, n, None, mask=mask)


def large_hosts():
    for n in [256, 1024, 4096]:
        for family in ["rigid", "axes", "box"]:
            yield sample_host(family, n, 530)
        yield bohr_host(n, 530)
    for q in [31, 67, 149]:
        yield dilate_host(q, 530)
    for k, length in [(32, 6), (64, 8), (128, 12), (8, 64), (16, 256)]:
        yield rows_host(k, length)
    for n in [272, 930, 3660, 65536]:
        yield sample_host("resonant", n, 530)

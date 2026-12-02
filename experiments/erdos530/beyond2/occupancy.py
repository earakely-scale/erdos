"""Measure the conditional mean number of occupied fibres over random slopes."""

import argparse
import csv
import math
import sys

import numpy as np

ANGLE_BITS = 56
ANGLE_SCALE = 1 << ANGLE_BITS
MASK = np.uint64(ANGLE_SCALE - 1)
RATIOS = (
    .14, .17, .20, .23, .26, .29, .32, .35, .38, .40, .42, .44, .46,
    .48, .50, .52, .55, .60, .65, .70, .75, .80, .90, 1.0, 1.2, 1.5, 2.0,
)


def is_prime(p):
    return p >= 2 and all(p % d for d in range(2, math.isqrt(p) + 1))


def families(n):
    rng = np.random.default_rng(530 + n)
    i = np.arange(n, dtype=np.int64)
    width = math.isqrt(n - 1) + 1
    side = math.ceil(n ** (1 / 3))
    radix = 2 * side
    prime = next(p for p in range(n, 2 * n) if is_prime(p))
    starts = np.sort(rng.choice(10_000, size=math.ceil(n / width), replace=False))
    return {
        "interval": i,
        "two_intervals": i + 5 * n * (i >= n // 2),
        "rank2_gap": i % width + (2 * width) * (i // width),
        "rank2_wide": i % width + (8 * n + 1) * (i // width),
        "rank3_gap": i % side + radix * ((i // side) % side) + radix**2 * (i // side**2),
        "random_blocks": i % width + (2 * width) * starts[i // width],
        "dense_random": np.sort(rng.choice(2 * n, size=n, replace=False)),
        "sparse_random": np.sort(rng.choice(n**2, size=n, replace=False)),
        "squares": i**2,
        "sidon": 2 * prime * i + i**2 % prime,
    }


def additive_counts(a):
    """Count ordered additive quadruples and increasing nonconstant 3-APs."""
    n = len(a)
    differences = np.concatenate([a[j] - a[:j] for j in range(1, n)])
    _, multiplicities = np.unique(differences, return_counts=True)
    energy = n * n + 2 * int(multiplicities @ multiplicities)

    progressions = 0
    for j in range(1, n - 1):
        targets = 2 * a[j] - a[:j]
        indices = np.searchsorted(a, targets)
        valid = indices < n
        progressions += np.count_nonzero(a[indices[valid]] == targets[valid])
    return energy, progressions


def proxy_samples(a, moduli, draws, seed):
    """Return per-slope scores E[occupied | slope] / sqrt(m*n)."""
    rng = np.random.PCG64(seed)
    a = (a - a[0]).astype(np.uint64)
    n = len(a)
    result = np.empty((draws, len(moduli)))
    for start in range(0, draws, 256):
        stop = min(draws, start + 256)
        theta = rng.random_raw(stop - start) & MASK
        angles = (theta[:, None] * a) & MASK
        angles.sort(axis=1)
        gaps = np.diff(angles, axis=1)
        wrap = ANGLE_SCALE - angles[:, -1]
        for j, m in enumerate(moduli):
            cutoff = ANGLE_SCALE / (2 * m)
            union = (np.minimum(gaps, cutoff).sum(axis=1) + np.minimum(wrap, cutoff))
            result[start:stop, j] = union * (math.sqrt(m / n) / ANGLE_SCALE)
    return result


def baselines(n, m):
    return n / 2 - n * (n - 1) / (8 * m), -m * math.expm1(-n / (2 * m))


def experiment(n, draws, writer):
    grid = {round(c * n) for c in RATIOS}
    ruzsa = {
        p * (p - 1): p
        for p in range(2, math.isqrt(2 * n) + 2)
        if is_prime(p) and .14 * n <= p * (p - 1) <= 2 * n
    }
    pair_modulus = round(3 * n / 4)
    moduli = sorted(grid | set(ruzsa) | {pair_modulus})
    for index, (name, a) in enumerate(families(n).items()):
        energy, progressions = additive_counts(a)
        if name == "interval":
            assert energy == (2 * n**3 + n) // 3
            assert progressions == (n - 1) ** 2 // 4
        if name == "sidon":
            assert energy == 2 * n * n - n and progressions == 0
        rng_seed = 530_000 * n + 2 * index
        scan = proxy_samples(a, moduli, draws, rng_seed)
        scores = dict(zip(moduli, scan.mean(axis=0)))
        best_grid = max(moduli, key=scores.__getitem__)
        best_ruzsa = max(ruzsa, key=lambda m: scores[m] * math.sqrt((ruzsa[m] - 1) / ruzsa[m]))
        selected = {best_grid, best_ruzsa, pair_modulus}
        validation = proxy_samples(a, sorted(selected), draws, rng_seed + 1)
        checks = dict(zip(sorted(selected), validation.T))
        for m in moduli:
            validation_scores = checks.get(m)
            factor = math.sqrt(m * n)
            pair, poisson = baselines(n, m)
            writer.writerow({
                "n": n, "family": name, "m": m, "c": f"{m / n:.9f}",
                "energy": energy, "ap3": progressions, "draws": draws,
                "scan_mean": f"{scores[m] * factor:.9f}",
                "scan_se": f"{scan[:, moduli.index(m)].std(ddof=1) * factor / math.sqrt(draws):.9f}",
                "validation_mean": "" if m not in selected else f"{validation_scores.mean() * factor:.9f}",
                "validation_se": "" if m not in selected else f"{validation_scores.std(ddof=1) * factor / math.sqrt(draws):.9f}",
                "pair_mean": f"{pair:.9f}", "poisson_mean": f"{poisson:.9f}",
                "ruzsa_prime": ruzsa.get(m, ""),
                "best_grid": int(m == best_grid), "best_ruzsa": int(m == best_ruzsa),
            })


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sizes", type=int, nargs="+", default=(128, 768, 3072))
    parser.add_argument("--draws", type=int, default=65536, help="slopes per family in each of two batches")
    args = parser.parse_args()
    if args.draws < 2 or min(args.sizes) < 16:
        parser.error("requires at least two slopes and sizes of at least 16")
    fields = (
        "n family m c energy ap3 draws scan_mean scan_se validation_mean validation_se "
        "pair_mean poisson_mean ruzsa_prime best_grid best_ruzsa"
    )
    writer = csv.DictWriter(sys.stdout, fieldnames=fields.split(), lineterminator="\n")
    writer.writeheader()
    for n in args.sizes:
        experiment(n, args.draws, writer)
        sys.stdout.flush()


if __name__ == "__main__":
    main()

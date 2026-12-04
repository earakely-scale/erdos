"""Finite checks for the low-energy Sidon bounds and the Bonferroni obstruction."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from math import comb, factorial, gcd, lcm, prod, sqrt
from pathlib import Path
from runpy import run_path


EXPERIMENTS = Path(__file__).resolve().parents[1]
occupied_exact = run_path(str(EXPERIMENTS / "beyond2" / "triples.py"))["occupied_exact"]
is_sidon = run_path(str(EXPERIMENTS / "lower-structured" / "check.py"))["is_sidon"]
ruzsa = run_path(str(EXPERIMENTS / "upper-stability" / "verify_independent.py"))["ruzsa"]


def level_bound(sizes, h):
    n = sum(sizes)
    assert n * h <= 1
    gain = h**3 * sum((n - size) * comb(size, 2) for size in sizes) / 2
    return n * h - comb(n, 2) * h**2 + gain


def tv_bound(sizes, h):
    return h**2 * (2 * sum(size**2 for size in sizes) - sum(sizes))


def exp_minus_partial(value, degree):
    """An upper bound for even degree and a lower bound for odd degree."""
    return sum((-value) ** j / factorial(j) for j in range(degree + 1))


def row_law(row, h, slope):
    """Integrate the single-window count over the intercept at a fixed slope."""
    angles = [x * slope % 1 for x in row]
    cuts = sorted({Q(0), Q(1), *(-a % 1 for a in angles), *((h - a) % 1 for a in angles)})
    probabilities = [Q(0)] * (len(row) + 1)
    for left, right in zip(cuts, cuts[1:]):
        shift = (left + right) / 2
        count = sum((a + shift) % 1 < h for a in angles)
        probabilities[count] += right - left
    return probabilities


def independent_row_law(rows, h, slope):
    probabilities = [Q(1)]
    for row in rows:
        updated = [Q(0)] * (len(probabilities) + len(row))
        for j, mass in enumerate(row_law(row, h, slope)):
            for i, previous in enumerate(probabilities):
                updated[i + j] += mass * previous
        probabilities = updated
    return probabilities


def circle_law(rows, m):
    """Exact law for up to three independently shifted rows with a common slope."""
    assert 1 <= len(rows) <= 3
    h = Q(1, 2 * m)
    cuts = {Q(0), Q(1)}
    for row in rows:
        for a, b in combinations(sorted(row), 2):
            gap = b - a
            for shift in (0, h, 1 - h):
                cuts.update((j + shift) / Q(gap) for j in range(gap))
    # Between consecutive crossings each row probability is affine in the slope.
    # Convolution gives degree at most three, so Simpson's rule is exact.
    cuts = sorted(cuts)
    law = [Q(0)] * (sum(map(len, rows)) + 1)
    for left, right in zip(cuts, cuts[1:]):
        for slope, weight in ((left, 1), ((left + right) / 2, 4), (right, 1)):
            for j, mass in enumerate(independent_row_law(rows, h, slope)):
                law[j] += weight * (right - left) * mass / 6
    return law


def check_circle():
    cases = (
        (((0,), (0,), (0,)), (3, 7)),
        (((0, 1, 2), (3, 5, 7, 9)), (5, 7)),
        (((0, 1), (0, 2, 3), (0, 2, 4, 6)), (5, 11)),
    )
    for rows, moduli in cases:
        sizes = list(map(len, rows))
        n = sum(sizes)
        for m in moduli:
            h = Q(1, 2 * m)
            law = circle_law(rows, m)
            assert sum(law) == 1 and min(law) >= 0
            assert sum(i * mass for i, mass in enumerate(law)) == n * h
            assert sum(comb(i, 2) * mass for i, mass in enumerate(law)) == comb(n, 2) * h**2
            assert 1 - law[0] >= level_bound(sizes, h)
            for row in rows:
                assert 1 - circle_law([row], m)[0] == occupied_exact(row, m) / m
            if max(sizes) == 1:
                assert law == [comb(n, i) * h**i * (1 - h) ** (n - i) for i in range(n + 1)]
            rate = n * h
            lower_exp = exp_minus_partial(rate, 23)
            # Positive excesses of a finite-support law occur only on its support.
            upper_tv = sum(max(0, mass - lower_exp * rate**i / factorial(i))
                           for i, mass in enumerate(law))
            assert upper_tv <= tv_bound(sizes, h)
            print(f"circle rows {sizes}, m={m}: occupied {1 - law[0]}, "
                  f"P(K>=3) {sum(law[3:])}")


def preserves_sums(mapping):
    images = {}
    for a, b in combinations_with_replacement(mapping, 2):
        image = mapping[a] + mapping[b]
        if images.setdefault(a + b, image) != image:
            return False
    return True


def check_field_extraction():
    # The three equal rows satisfy 0+2=1+1 on their indices.
    # Their shifts are pairwise independent, and satisfy this same equality.
    rows = ((0, 1, 2), (0, 2), (0, 1, 2))
    indices = {7 * i + j: i for i, row in enumerate(rows) for j in row}
    assert preserves_sums(indices)
    m, template = 7, {0, 1, 3}
    assert is_sidon(template, m)
    for prime in (29, 43):
        width = prime // (2 * m)
        total = 0
        witnesses = set()
        for u, v in product(range(prime), repeat=2):
            offsets = [(a, (a * u + i * v) % prime) for a, i in indices.items()]
            for shift in range(prime):
                selected = {}
                for a, offset in offsets:
                    value = (offset + shift) % prime
                    label = value % m
                    if value < m * width and label in template:
                        selected.setdefault(label, a)
                total += len(selected)
                witnesses.add(tuple(selected.values()))
        assert all(is_sidon(points) for points in witnesses)
        mean = Q(total, prime**3)
        assert mean >= len(template) * level_bound(list(map(len, rows)), Q(width, prime))
        print(f"field P={prime}: {prime**3} maps, {len(witnesses)} Sidon witnesses, mean {mean}")


def interval_energy(length):
    return (2 * length**3 + length) // 3


def check_translates(representatives, template, modulus):
    """Use the supplied input point at each occupied label; check every translate."""
    assert is_sidon(template, modulus)
    sizes = []
    for shift in range(modulus):
        labels = [(t + shift) % modulus for t in template]
        chosen = [representatives[v] for v in labels if v in representatives]
        assert is_sidon(chosen)
        sizes.append(len(chosen))
    mean = Q(sum(sizes), modulus)
    assert mean == Q(len(template) * len(representatives), modulus)
    return mean, max(sizes)


def field_window_counts(points, prime, m):
    """Exact histogram over all affine maps for one of Park's windows."""
    # Multiplication by m^(-1) turns W_0 into [0,width) and permutes the affine maps.
    width = prime // (2 * m)
    assert width and prime % m
    histogram = Counter()
    for slope in range(prime):
        residues = [0] * prime
        for x in points:
            residues[(slope * x) % prime] += 1
        count = sum(residues[:width])
        for start in range(prime):
            histogram[count] += 1
            count += residues[(start + width) % prime] - residues[start]
    assert sum(histogram.values()) == prime**2
    return histogram


def check_obstruction():
    k, length = 3, 27
    n = k * length
    base = n**3
    # Compact integer model of the same additive relations in a restricted input.
    mapping = {base**(i + 1) + x: j * (2 * length - 1) + x
               for i, j in enumerate((0, 1, 3)) for x in range(length) if (x + i) % 5}
    assert 4 * len(mapping) >= 3 * n
    assert preserves_sums(mapping) and preserves_sums({b: a for a, b in mapping.items()})
    full = [base**i + x for i in range(1, k + 1) for x in range(length)]
    sums = Counter(a + b for a, b in product(full, repeat=2))
    assert sum(v**2 for v in sums.values()) == interval_energy(length) * (2 * k**2 - k)
    assert len({a - b for a, b in product(full, repeat=2)}) <= (2 * length - 1) * (k**2 - k + 1)
    dense_map = dict(zip(full, range(n)))
    assert preserves_sums(dense_map)
    template, modulus = ruzsa(11)
    assert modulus >= n
    mean, best = check_translates({v: a for a, v in dense_map.items()}, template, modulus)
    assert mean == Q(n, 11)
    print(f"separated rows mapped to [0,{n - 1}]: mean {mean}, best extracted {best}")
    prime, m = 509, 3 * len(mapping) // 4
    law = field_window_counts(mapping.values(), prime, m)
    occupied = Q(prime**2 - law[0], prime**2)
    for degree in (4, 6):
        raw = sum((-1)**(j + 1) * comb(count, j) * mass
                  for count, mass in law.items() for j in range(1, degree + 1))
        penalty = sum(comb(count - 1, degree) * mass for count, mass in law.items() if count)
        expected = Q(raw, prime**2)
        assert expected == occupied - Q(penalty, prime**2) < 0
        print(f"restricted rows {len(mapping)}/{n}, P={prime}, m={m}: "
              f"occupied {occupied}, raw order {degree} {expected}")

    for k in (3, 10, 100, 65536):
        length = k**3
        n = k * length
        t = (3 * length + 3) // 4
        assert 2 * length - 1 <= 3 * t - 4
        assert 384 * comb(t - 1, 4) >= length**4
        assert 64 * 2 * 384 == 49152 < 256**2 and n**9 == length**12
        if k == 65536:
            m = 3 * n // 4
            upper_raw = 1 - Q(length**3, 49152 * m**2)
            distance = Q(4 * n * length, n**3) + Q(2 * k * length**2 - n, (2 * m)**2)
            assert upper_raw < -1 and distance < Q(1, 50000)
            print(f"k={k}, m=3N/4: raw per window <= {upper_raw}, "
                  f"Poisson TV <= {float(distance):.8f}")


def certify_affine_maps(points, modulus=None):
    """Certify full rational constraint rank by elimination modulo a prime."""
    # Constants always survive. On integers, the identity coordinate survives too.
    target_rank = len(points) - (1 if modulus else 2)
    field = 1009
    first_pair = {}
    pivots = {}
    for i, j in combinations_with_replacement(range(len(points)), 2):
        key = points[i] + points[j]
        if modulus:
            key %= modulus
        if key not in first_pair:
            first_pair[key] = (i, j)
            continue
        a, b = first_pair[key]
        row = Counter((i, j))
        row.subtract((a, b))
        vector = {col: val % field for col, val in row.items() if val % field}
        while vector:
            pivot = min(vector)
            coeff = vector[pivot]
            if pivot not in pivots:
                inv = pow(coeff, -1, field)
                pivots[pivot] = {col: val * inv % field for col, val in vector.items()}
                break
            for col, val in pivots[pivot].items():
                updated = (vector.get(col, 0) - coeff * val) % field
                if updated:
                    vector[col] = updated
                else:
                    vector.pop(col, None)
        if len(pivots) == target_rank:
            return len(points) - target_rank
    raise AssertionError(f"rank {len(pivots)} below expected {target_rank}")


def check_residues():
    for primes in ((5, 7), (5, 7, 11)):
        period = prod(primes)
        residues = [r for r in range(period) if gcd(r, period) == 1]
        k = len(residues)
        masks = [sum(1 << ((r - d) % period) for r in residues) for d in range(period)]
        difference_counts = [(masks[0] & shifted).bit_count() for shifted in masks]
        energy = sum(count**2 for count in difference_counts)
        ratio = prod(1 + Q(1, (p - 1)**3) for p in primes)
        assert energy == Q(k**4, period) * ratio < Q(2 * k**4, period)
        smallest = k
        for d, e in product(range(period), repeat=2):
            actual = (masks[0] & masks[d] & masks[(d + e) % period]).bit_count()
            expected = prod(p - len({0, d % p, (d + e) % p}) for p in primes)
            assert actual == expected
            smallest = min(smallest, actual)
        assert 32 * period**2 * smallest >= k**3

        # The factorial moments used for the sieve, including offsets equal modulo a prime.
        for length in (3, 7, 10):
            block_counts = [sum(gcd(y + j, period) == 1 for j in range(length))
                            for y in range(period)]
            for degree in range(1, min(4, length) + 1):
                moment = sum(comb(count, degree) for count in block_counts)
                counted = sum(prod(p - len({j % p for j in offsets}) for p in primes)
                              for offsets in combinations(range(length), degree))
                assert moment == counted
        print(f"period {period}: {period**2} triple counts, minimum {smallest}, "
              f"cyclic energy {energy}")

    period = 35
    residues = [r for r in range(period) if gcd(r, period) == 1]
    for omitted in ((), (1,), (2, 13)):
        keep = [r for r in residues if r not in omitted]
        assert certify_affine_maps(keep, period) == 1
    points = [r + period * j for r in residues for j in range(5)]
    keep = [a for a in points if a % 13 != 1]
    assert certify_affine_maps(points) == certify_affine_maps(keep) == 2
    print(f"sum-preserving maps: constants on three cyclic samples, "
          f"affine on {len(points)} and {len(keep)} integer points")

    # Q=16, H=5. The displayed Singer witness can be checked just by its differences.
    period, k = 5, 4
    q = 2**k
    modulus = q*q + q + 1
    length = 5 * modulus // (4 * k)
    assert length >= k**3 and gcd(modulus, period) == 1
    template = [0, 20, 39, 44, 50, 52, 79, 86, 117, 127, 139, 142, 143, 160, 188, 197, 211]
    assert len(template) == q + 1
    for period, length in ((period, length), (5 * 7 * 13, 2)):
        representatives = {}
        population = 0
        for a in range(length * period):
            if gcd(a, period) == 1:
                representatives.setdefault(a % modulus, a)
                population += 1
        steps = length * period // modulus
        common = gcd(modulus, period)
        remaining = period // common
        inverse = pow(modulus, -1, remaining)
        for a in range(modulus):
            count = sum(gcd(a + j * modulus, period) == 1 for j in range(steps))
            if gcd(a, common) == 1:
                assert count == sum(gcd(inverse * a + j, remaining) == 1 for j in range(steps))
            else:
                assert count == 0
            if count:
                assert a in representatives
        mean, best = check_translates(representatives, template, modulus)
        print(f"reduced residues N={population}, m={modulus}, common factor {common}: "
              f"{len(representatives)} occupied, mean {mean}, best extracted {best}")


def prime_factors(n):
    divisors = []
    candidate = 2
    while candidate * candidate <= n:
        if n % candidate == 0:
            divisors.append(candidate)
            while n % candidate == 0:
                n //= candidate
        candidate += 1
    if n > 1:
        divisors.append(n)
    return divisors


def check_sieve():
    for exponent, prime in product((1, 3, 9), (2, 3, 5)):
        q = prime**exponent
        for divisor in prime_factors(q*q + q + 1):
            if divisor >= 5:
                assert (divisor - 1) % (3 * exponent) == 0
                assert pow(prime, 3 * exponent, divisor) == 1
                assert pow(prime, exponent, divisor) != 1
    for cutoff, prime in product((8, 17, 31), (5, 7, 19)):
        allowed = []
        phi, mobius = {}, {}
        for d in range(1, cutoff + 1):
            factors = prime_factors(d)
            if prime not in factors and prod(factors) == d:
                allowed.append(d)
                phi[d] = prod(p - 1 for p in factors)
                mobius[d] = (-1)**len(factors)
        normalizer = sum(Q(1, phi[d]) for d in allowed)
        assert normalizer >= sum(Q(1, d) for d in range(1, cutoff + 1)) / 20
        dual = {d: Q(mobius[d], phi[d]) / normalizer for d in allowed}
        weights = {d: d * sum(mobius[e // d] * dual[e] for e in allowed if e % d == 0)
                   for d in allowed}
        assert weights[1] == 1 and all(abs(weights[d]) <= d for d in allowed)
        for e in allowed:
            assert sum(weights[d] / d for d in allowed if d % e == 0) == dual[e]
        quadratic = sum(weights[d] * weights[e] / lcm(d, e) for d, e in product(allowed, repeat=2))
        assert quadratic == 1 / normalizer
        progression = [1 + prime * i for i in range(100, 251)]
        prime_count = sum(prime_factors(n) == [n] for n in progression)
        majorant = sum(sum(weights[d] for d in allowed if n % d == 0)**2 for n in progression)
        assert prime_count <= majorant <= len(progression) * quadratic + sum(map(abs, weights.values()))**2
    print("Singer modulus order checks and nine exact sieve quadratic forms passed")


def check_constants():
    rate = Q(2, 3)
    mass_sum = sum(w*w*(1 - w) for w in (Q(1, 2), Q(1, 2)))
    balanced = rate - rate**2 / 2 + rate**3 * mass_sum / 4
    assert balanced == Q(25, 54)
    assert Q(3, 4) * balanced**2 == 3 * Q(25, 108)**2 > Q(2, 5)**2
    rate = Q(5, 4)
    exp_lower = exp_minus_partial(rate, 15)
    exp_upper = exp_minus_partial(rate, 16)
    assert 0 < exp_lower < exp_upper < 1
    assert Q(2, 5) * (1 - exp_upper)**2 > Q(9, 20)**2
    assert Q(4, 5) * (1 - exp_upper)**2 > Q(63, 100)**2
    print(f"balanced levels {sqrt(3) * 25 / 108:.8f}, "
          f"small independent parts {sqrt(2 / 5) * (1 - float(exp_upper)):.8f}, "
          f"Singer periods {sqrt(4 / 5) * (1 - float(exp_upper)):.8f}")


if __name__ == "__main__":
    check_constants()
    check_circle()
    check_field_extraction()
    check_obstruction()
    check_residues()
    check_sieve()

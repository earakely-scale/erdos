"""Independent small finite checks of the obstruction, symbol count and occupancy mean."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import comb, gcd, isqrt, lcm

from diagnostics import symbol_count
from hosts import is_sidon, ruzsa


def subsets(items):
    for k in range(len(items)+1):
        yield from combinations(items, k)


def raw_lifts():
    count = 0
    moduli = [5, 6, 7, 10]
    stride = lcm(*moduli)
    for w, rows in [(2, 3), (3, 3), (4, 3)]:
        host = [j+stride*y for y in range(rows) for j in range(w)]
        h = (1 + isqrt(8*w-7))//2
        for chosen in subsets(host):
            if not is_sidon(chosen):
                continue
            for m in moduli:
                for u in range(m):
                    bins = Counter(u*a % m for a in chosen)
                    if not is_sidon(bins, m):
                        continue
                    assert len(bins) <= h
                    if max(bins.values(), default=0) <= 2:
                        assert len(chosen) <= 2*h
                    if m//gcd(u, m) >= w:
                        assert len(chosen)-len(bins) <= rows-1
                    count += 1
    return count


def symbol_spaces():
    count = 0
    for p in [3, 5]:
        for points in subsets([0, 1, 2, 3, 5, 6]):
            pairs = list(combinations_with_replacement(range(len(points)), 2))
            solutions = []
            for values in product(range(p), repeat=len(points)):
                images = {}
                if all(images.setdefault(points[i]+points[j], (values[i]+values[j]) % p)
                       == (values[i]+values[j]) % p for i, j in pairs):
                    solutions.append(values)
            symbols = set(zip(*solutions))
            classes, dimension = symbol_count(points, p)
            assert classes == len(symbols) and p**dimension == len(solutions)
            count += 1
    return count


def occupancy():
    count = 0
    for v in range(3, 12):
        for m in range(2, v+1):
            for n in range(1, v+1):
                hits = sum(len({a % m for a in chosen}) for chosen in combinations(range(v), n))
                missed = sum(comb(v-len(range(r, v, m)), n) for r in range(m))
                assert hits == m*comb(v, n)-missed
                count += 1
    assert Fraction(1, 8) < Fraction(4, 27)
    return count


def translated_energy():
    """Check the fourth-moment upper bound by enumeration of actual translates."""
    cases = 0
    for q in [3, 5, 7]:
        template, m = ruzsa(q)
        k = len(template)
        for multipliers in [(1, -1), (1, -1, 1)]:
            t = len(multipliers)
            total = 0
            for rest in product(range(m), repeat=t-1):
                weights = Counter((a*x+v) % m for a, v in zip(multipliers, (0, *rest))
                                  for x in template)
                sums = Counter()
                for a, fa in weights.items():
                    for b, fb in weights.items():
                        sums[(a+b) % m] += fa*fb
                excess = m*sum(f*f for f in sums.values()) - (t*k)**4
                assert excess >= 0
                total += excess
            assert total <= m**(t-1) * 3*m*t*t*(2*k*k-k)
            cases += 1
    return cases


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    print("Affine-template tests on integer Sidon subsets:", raw_lifts())
    print("Symbol spaces checked against all scalar maps:", symbol_spaces())
    print("Hypergeometric occupancy means:", occupancy())
    print("Cyclic fourth-moment bounds checked on complete shift families:", translated_energy())

"""Integer and rational tests for interval Sidon counting. Run python3 -ISB check.py."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import comb


def check(value, message):
    if not value:
        raise ValueError(message)


def log_bounds(n):
    y = F(n - 1, n + 1)
    terms = 48
    lo = 2 * sum(y**j / j for j in range(1, 2*terms, 2))
    return lo, lo + 2*y**(2*terms+1) / ((2*terms+1)*(1-y*y))


def constants():
    lo, hi = log_bounds(5)
    check(lo > F(8, 5), "derivative at 4")
    for t in (1, 2, 3):
        check(4*log_bounds(1+t)[1]**2 < t*lo**2, "smaller clique")
    a, b = log_bounds(2)
    check(F("1.160964") < lo/(2*b) < hi/(2*a) < F("1.160965"),
          "base two exponent")
    c, d = log_bounds(7)
    check(F("1.061")**2 < c*c/(7*b*b) < d*d/(7*a*a) < F("1.062")**2,
          "maximal lower bound")
    print("t=4 certified, 1.160964 < log_2(5)/2 < 1.160965")
    print("1.061 < log_2(7)/sqrt(7) < 1.062")


def moment_maximum():
    for q in (F(585787, 10**6), F(2, 3), F(186757, 216000), F(9, 10)):
        # h(2) <= sqrt(2) q, and for t>=3 use 1 < sqrt(3) q.
        check(0 < q < 1 and (2-q)**2 <= 2 and 1 < 3*q*q, "retention")
        for c in (F(1, 2), F(1), F(3)):  # c = exp(lambda)-1
            lower = log_bounds(1+c*q)[0]
            second = log_bounds(1+c*(1-(1-q)**2))[1]
            tail = log_bounds(1+c)[1]
            check(second**2 < 2*lower**2 and tail**2 < 3*lower**2,
                  "moment maximum")
        print(f"q={q} t=1 certified for exp(lambda)=3/2,2,4")


def sidon(xs, modulus=None):
    sums = [x+y for x, y in combinations_with_replacement(xs, 2)]
    if modulus:
        sums = [s % modulus for s in sums]
    return len(set(sums)) == len(sums)


def by_differences(m):
    counts = Counter()

    def visit(xs, used, start):
        counts[len(xs)] += 1
        for y in range(start, m):
            new = {y-x for x in xs}
            if used.isdisjoint(new):
                visit(xs+[y], used | new, y+1)

    visit([], set(), 0)
    return counts


@lru_cache(None)
def interval(m):
    # The largest Sidon subset size for every survivor mask, by deleting a site.
    size = [0] * (1 << m)
    counts = Counter()
    moments = Counter()
    maximal = 0
    for mask in range(1 << m):
        xs = [i for i in range(m) if (mask >> i) & 1]
        if sidon(xs):
            counts[len(xs)] += 1
            size[mask] = len(xs)
            maximal += all(not sidon(xs+[i]) for i in range(m) if i not in xs)
        else:
            size[mask] = max(size[mask ^ (1 << i)] for i in xs)
        moments[len(xs)] += 2**size[mask]
    return counts, maximal, moments


def counts_test():
    totals = []
    for m in range(17):
        counts, _, _ = interval(m)
        check(counts == by_differences(m), "inconsistent Sidon counts")
        totals.append(sum(counts.values()))
    print("M=0..16 counts by sums and differences:", *totals)


def multiply(a, b):
    out = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return out


def binomial_row(n):
    return [comb(n, j) for j in range(n+1)]


def section(v, residues, t, extra):
    # Use zero-based sites. Expose the first t copies of each class only.
    m = v*t + extra
    r = len(residues)
    check(sidon(residues, v), "modular collision")
    parts = [[x+j*v for j in range(t)] for x in residues]
    counts, maximal, moments = interval(m)
    choices = Counter()
    for row in product(*[[None]+part for part in parts]):
        xs = [x for x in row if x is not None]
        check(sidon(xs), "integer collision")
        choices[len(xs)] += 1
    for j in range(r+1):
        check(choices[j] == comb(r, j)*t**j <= counts[j], "count polynomial")
    check(maximal * 2**(t-1) >= t**r, "maximal count")
    # coefficient k is the sum of 2^hits over every mask of size k
    poly = binomial_row(m-r*t)
    for _ in parts:
        poly = multiply(poly, [1]+[2*b for b in binomial_row(t)[1:]])
    masks = [sum(1 << i for i in part) for part in parts]
    direct = Counter()
    for mask in range(1 << m):
        direct[mask.bit_count()] += 2**sum(bool(mask & a) for a in masks)
    for k, val in enumerate(poly):
        check(direct[k] == val <= moments[k], "fixed-size moment")
    for q in (F(1, 3), F(2, 3)):
        total = sum(c*q**k*(1-q)**(m-k) for k, c in enumerate(poly))
        check(total == (2-(1-q)**t)**r, "Bernoulli moment")
    print(f"M={m:2} v={v:2} t={t} sections={sum(choices.values()):3} "
          f"Sidon={sum(counts.values()):4} maximal={maximal:4} masks={1<<m}")


def collision_bound():
    # Every subset of seven positions with distinct positive gaps.
    families = 0
    for mask in range(1, 1 << 7):
        xs = [i for i in range(7) if mask >> i & 1]
        if not sidon(xs):
            continue
        gaps = [j-i for i in xs for j in xs if i < j]
        check(len(set(gaps)) == len(gaps), "repeated gap")
        check(len(xs) <= 2**(len(xs)-1) <= 2**len(gaps), "extension cost")
        families += 1
    print(f"Seven-position nonempty Sidon subsets checked: {families}")


if __name__ == "__main__":
    constants()
    moment_maximum()
    counts_test()
    collision_bound()
    for t in range(1, 6):
        section(3, [0, 1], t, 1)
    for t in (1, 2):
        section(7, [0, 1, 3], t, 2)
    section(13, [0, 1, 3, 9], 1, 1)

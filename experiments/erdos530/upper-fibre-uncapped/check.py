"""Exact constants and finite Bohr-window tests for the eight-block host."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import ceil, floor, gcd, isqrt, lcm, prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "upper-stability"))
from verify_independent import is_sidon, ruzsa


DELETION = tuple(Q(x, 100) for x in (55, 62, 30, 53, 62, 64, 28, 46))
BETA_SQUARED = Q(3, 4)**2 / 2
TAU = Q(1, 100000)
RHO = Q(1, 500)


def fibre_weights(size, period):
    """Exact hit probabilities, including zero for an empty residue fibre."""
    return [1 - prod(DELETION[8*x // size] for x in range(a, size, period))
            for a in range(period)]


def continuous_moment(t):
    """Integrate the squared hit weight on [0,t) between projected block ends."""
    cuts = sorted({t} | {Q(i, 8) % t for i in range(9)})
    moment = Q(0)
    for left, right in zip(cuts, cuts[1:]):
        miss = Q(1)
        x = left
        while x < 1:
            miss *= DELETION[floor(8*x)]
            x += t
        moment += (right - left) * (1 - miss)**2
    return moment


def check_constants():
    ratios = {Q(i, 8*j) for i in range(1, 9) for j in range(1, 5)}
    knots = sorted(t for t in ratios if Q(1, 4) <= t <= 1)
    assert len(knots) == 11 and (knots[0], knots[-1]) == (Q(1, 4), 1)
    moments = {t: continuous_moment(t) for t in knots}
    for t in knots:
        # On this grid every projected cut is a grid point.
        size = lcm(8, t.denominator)
        weights = fibre_weights(size, int(size*t))
        assert sum(w*w for w in weights) == size*moments[t]
    for a, b in zip(knots, knots[1:]):
        assert continuous_moment((a+b)/2) == (moments[a]+moments[b])/2

    maximum = max(moments.values())
    # Theorem 9 of upper-hosts tabulates 2J. Here m = sqrt(M).
    assert 2*maximum == Q(13822219, 25000000)
    assert maximum == Q(13822219, 50000000)
    assert [t for t in knots if moments[t] == maximum] == [Q(3, 4)]
    assert moments[1] == Q(10709, 40000)
    assert Q(1, 4) < maximum

    core = Q("0.52578")
    extra = Q("0.00138")
    beta_lower = Q("0.53033")
    assert maximum < core**2 and beta_lower**2 < BETA_SQUARED == Q(9, 32)
    assert beta_lower - core == Q("0.00455")
    assert 0 < TAU <= Q(1, 100)
    assert 2*((96+1)*TAU)**2 < extra**2
    assert core + extra == Q("0.52716") and beta_lower - RHO == Q("0.52833")
    assert core + extra + RHO + Q(1, 1000) < beta_lower
    assert 2*(1 + 96*TAU)**2 < 2**2
    print(f"Theorem 9: {len(knots)} endpoints, max J = {maximum} at 3/4, J(1) = {moments[1]}.")
    print("Theorem H: beta - sqrt(max J) > 0.00455. After cover excess and edits,"
          " the gap exceeds 1/1000 for all sufficiently large M.")


def check_window(marks, length, size, period, step, origin, T, delta):
    """Check the energy, boundary comparison, two extension costs and Lemma 6′."""
    assert all(0 <= b < length for b in marks) and is_sidon(marks)
    assert length <= period // gcd(step, period)
    assert T >= 1 and 0 < delta < Q(1, 2)

    def image(j):
        return (origin + step*j) % period

    weights = fibre_weights(size, period)
    squares = [w*w for w in weights]
    norm_squared = sum(squares)
    jumps = {a for a in range(period) if weights[a] != weights[a-1]}
    assert jumps <= {(i*size + 7)//8 % period for i in range(9)}
    if 4*period >= size:
        assert abs(norm_squared - size*continuous_moment(Q(period, size))) <= 9

    radius = delta*period
    offsets = []
    for shift in range(-floor(T), floor(T)+1):
        residue = step*shift % period
        if min(residue, period-residue) <= radius:
            offsets.append(shift)
    count = len(offsets)
    assert 0 in offsets and count*ceil(1/delta) >= T
    multiplicity = Counter(b+shift for b in marks for shift in offsets)
    assert sum(n*n for n in multiplicity.values()) <= len(marks)*count + count*(count-1)

    near = {(a+j) % period for a in jumps for j in range(-floor(2*radius), floor(2*radius)+1)}
    near_bound = len(jumps)*(4*radius + 1)
    assert len(near) <= near_bound
    for b in marks:
        for shift in offsets:
            moved = image(b + shift)
            assert weights[image(b)] == weights[moved] or moved in near

    extended = range(-floor(T), length+floor(T))
    A = norm_squared + 2*T
    D = near_bound + 2*T
    assert sum(squares[image(z)] for z in extended) <= A
    assert sum(image(z) in near for z in extended) <= D

    # For nonnegative lhs, lhs <= sqrt(E)*(sqrt(A)+sqrt(D)) iff
    # lhs^2/E - A - D <= 2*sqrt(A*D). Only square a positive excess.
    lhs = sum(weights[image(b)] for b in marks)
    E = 1 + Q(len(marks), count)
    excess = lhs**2 / E - A - D
    assert excess <= 0 or excess**2 <= 4*A*D


def check_examples():
    tested = 0
    for s in range(6):
        for marks in combinations(range(5), s):
            if is_sidon(marks):
                for step in (1, 2, -2):
                    for origin in range(5):
                        check_window(marks, 5, 13, 5, step, origin, Q(13, 2), Q(2, 5))
                        tested += 1
    # An integer Sidon set whose sums collide modulo 4, and a constant weight.
    check_window([0, 1, 3], 4, 7, 4, -1, 3, 1, Q(1, 8))
    check_window([0], 1, 1, 1, 0, 0, 3, Q(1, 7))
    tested += 2

    for p in (7, 31, 61, 101):
        marks, L = ruzsa(p)
        # Vary the size M, period v, step d and origin u. Nonunits are
        # injective up to their additive order. Some periods have empty fibres.
        for size, period, step, origin in (
            (L, L, 1, L-1),
            (4*L+3, L, -1, 0),
            (3*L//4+1, L+1, p, L//3),
            (8*L//3+1, 2*L, 2, 2*L-1),
            (3*L-1, 2*L+1, L+1, L//2),
        ):
            for T, delta in ((Q(7, 2), Q(1, 32)), (2*isqrt(L)+1, Q(1, 6))):
                check_window(marks, L, size, period, step, origin, T, delta)
                tested += 1
    print(f"Lemma 6′: {tested} finite cases passed, including Ruzsa sets at p = 7, 31, 61, 101.")


def check_two_residues():
    pair_mean = 1 - sum(q*DELETION[(i+2) % 8] for i, q in enumerate(DELETION))/8
    assert pair_mean == Q(3037, 4000) > Q(3, 4)
    assert len({pow(2, j, 101) for j in range(100)}) == 100
    marks, length = ruzsa(101)
    size, shift = 2*length, 5051
    labels = {(r+115) % length for r in marks}
    assert is_sidon(labels) and len(labels) == 100
    assert {15, 324, 1783, 3607} <= labels

    def options(j):
        return 2*j, (2*j+shift) % size

    assert len({x for j in range(length) for x in options(j)}) == size
    mean = sum(1 - prod(DELETION[8*x // size] for x in options(j)) for j in labels)
    assert mean == Q(94299, 1250) and mean**2 > BETA_SQUARED*size
    first = [options(j)[0] for j in (1783, 3607)]
    second = [options(j)[1] for j in (15, 324)]
    assert first == [3566, 7214] and second == [5081, 5699]
    assert sum(first) == sum(second) == 10780
    print(f"Two residues: limiting mean per label {pair_mean} > 3/4. At M = {size},"
          f" the displayed system has mean {mean} and a transversal with a repeated sum.")


if __name__ == "__main__":
    check_constants()
    check_examples()
    check_two_residues()

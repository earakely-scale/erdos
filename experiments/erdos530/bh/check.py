#!/usr/bin/env python3
"""Run offline with python3 check.py. Uses only the standard library."""

from fractions import Fraction
from itertools import combinations, combinations_with_replacement, pairwise, product
from math import floor


def fractional_part(value):
    return value - floor(value)


def phase_measures(a, b, modulus, theta, width):
    """Integrate retention and collision over eta at fixed theta."""
    bases = (a * modulus * theta, b * modulus * theta)
    endpoints = {Fraction(0), Fraction(1)}
    for base in bases:
        endpoints.add(fractional_part(-base))
        endpoints.add(fractional_part(width - base))

    retention_a = retention_b = collision = Fraction(0)
    for left, right in pairwise(sorted(endpoints)):
        eta = (left + right) / 2
        x, y = (base + eta for base in bases)
        keep_a = fractional_part(x) < width
        keep_b = fractional_part(y) < width
        length = right - left
        if keep_a:
            retention_a += length
        if keep_b:
            retention_b += length
        if keep_a and keep_b and (floor(x) - floor(y)) % modulus == 0:
            collision += length
    return retention_a, retention_b, collision


def collision_measure(a, b, modulus, h):
    """Integrate affine phase measures between all theta breakpoints."""
    width = Fraction(1, h)
    endpoints = {Fraction(0), Fraction(1)}
    # Endpoints wrap when a*m*theta or b*m*theta hits Z or Z+width.
    # Endpoints meet when (a-b)*m*theta hits Z, Z+width or Z-width.
    # A grid at all multiples of 1/h for each slope includes these events.
    for coefficient in (a, b, a - b):
        divisions = abs(coefficient) * modulus * h
        endpoints.update(Fraction(i, divisions) for i in range(1, divisions))

    area = Fraction(0)
    for left, right in pairwise(sorted(endpoints)):
        retained_a, retained_b, collision = phase_measures(
            a, b, modulus, (left + right) / 2, width
        )
        assert retained_a == retained_b == width
        area += (right - left) * collision
    return area


def multiply_by_root(element, polynomial, q):
    """Multiply by X modulo a monic polynomial with given lower coefficients."""
    leading = element[-1]
    shifted = (0,) + element[:-1]
    return tuple(
        (value - leading * coefficient) % q
        for value, coefficient in zip(shifted, polynomial)
    )


def bose_chowla(q, h):
    """Find a primitive polynomial by enumeration, for small prime q."""
    modulus = q**h - 1
    one = (1,) + (0,) * (h - 1)
    targets = {(a, 1) + (0,) * (h - 2) for a in range(q)}
    for polynomial in product(range(q), repeat=h):
        if polynomial[0] == 0:
            continue
        element = one
        logarithms = []
        for exponent in range(modulus):
            if element in targets:
                logarithms.append(exponent)
            element = multiply_by_root(element, polynomial, q)
            if element == one:
                # An orbit of length q**h - 1 exhausts all nonzero elements.
                if exponent + 1 == modulus:
                    assert len(logarithms) == q
                    return modulus, logarithms
                break
    raise ValueError(f"No primitive polynomial at {q=}, {h=}")


def main():
    cases = 0
    for h, modulus in product(range(2, 6), (1, 2, 3, 5)):
        for a, b in combinations(range(-3, 4), 2):
            actual = collision_measure(a, b, modulus, h)
            assert actual == Fraction(1, h * h * modulus), (a, b, modulus, h, actual)
            cases += 1
    print(f"Exact retention and pair collision checks passed for {cases} cases.")

    for q, h in product((2, 3, 5), range(2, 6)):
        modulus, labels = bose_chowla(q, h)
        sums = [sum(terms) % modulus for terms in combinations_with_replacement(labels, h)]
        assert len(sums) == len(set(sums)), (q, h, labels)
        print(f"q={q}, h={h}, m={modulus}, B_h labels={labels}, distinct sums={len(sums)}")


if __name__ == "__main__":
    main()

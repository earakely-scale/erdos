"""Verify the factorial certificate at r = 457/500 using integer arithmetic."""

import csv
from math import gcd
from pathlib import Path


D = 27720
K = 90
R_NUM, R_DEN = 457, 500
PRIMES = (2, 3, 5, 7, 11)
LOG_SCALE = 32768


def check_equal(label, actual, expected):
    if actual != expected:
        raise ValueError(f"{label} gave {actual}, expected {expected}")


def read_coefficients():
    path = Path(__file__).with_name("coefficients.csv")
    with path.open(newline="", encoding="ascii") as table:
        reader = csv.reader(table)
        check_equal("CSV header", next(reader), ["d", "a", "b"])
        entries = [(int(d), int(a), int(b)) for d, a, b in reader]

    divisors = [d for d in range(1, D + 1) if D % d == 0]
    check_equal("number of divisors", len(divisors), 96)
    check_equal("divisor column", [d for d, _, _ in entries], divisors)
    return [(d, a) for d, a, _ in entries], [(d, b) for d, _, b in entries]


def weight(terms, k):
    return sum(c * (k // d) for d, c in terms)


def entropy_vector(terms):
    """Coefficient of log(p) in the sum of c * (D/d) * log(D/d)."""
    vector = [0] * len(PRIMES)
    for d, c in terms:
        scale = D // d
        rest = scale
        for i, p in enumerate(PRIMES):
            while rest % p == 0:
                rest //= p
                vector[i] += c * scale
        check_equal(f"unfactored part of {scale}", rest, 1)
    return tuple(vector)


def audit_row(name, terms, expected_range, expected_entropy):
    balance = weight(terms, D)
    weights = [weight(terms, k) for k in range(D)]
    extrema = (min(weights), max(weights))
    entropy = entropy_vector(terms)
    check_equal(f"{name} balance", balance, 0)
    check_equal(f"{name} weight range", extrema, expected_range)
    check_equal(f"{name} entropy vector", entropy, expected_entropy)
    print(f"{name} balance = {balance}, weight range = {extrema}, entropy = {entropy}")
    return weights, entropy


def scaled_log2_bounds(p):
    """Integer floor and ceiling of LOG_SCALE * log2(p)."""
    power = p ** LOG_SCALE
    floor = power.bit_length() - 1
    ceil = floor if power == 1 << floor else floor + 1
    return floor, ceil


def main():
    a, b = read_coefficients()
    wa, ea = audit_row("a", a, (-253, 15), (148642, 119358, 47870, 23933, 15873))
    wb, eb = audit_row("b", b, (0, 1078), (673864, 359673, 188925, 149604, 82808))
    top_min = min(wb[1:K])
    check_equal("upper-row minimum on residues 1 through 89", top_min, 58)
    print(f"minimum W_b on 1..{K - 1} = {top_min}")

    # Clear the denominators in L - r U, then remove a common positive factor.
    factor_a = R_DEN * top_min * (K - 1)
    factor_b = R_NUM * max(wa) * K
    common = gcd(factor_a, factor_b)
    factor_a //= common
    factor_b //= common
    difference = tuple(factor_a * x - factor_b * y for x, y in zip(ea, eb))
    print(f"{factor_a} E_a - {factor_b} E_b has log coefficients {difference}")

    margin = 0
    for p, coefficient in zip(PRIMES, difference):
        lower, upper = scaled_log2_bounds(p)
        margin += coefficient * (lower if coefficient >= 0 else upper)
        print(f"{lower} <= {LOG_SCALE} log2({p}) <= {upper}")
    check_equal("integer lower bound for the scaled log difference", margin, 85483160)
    print(f"integer margin = {margin} > 0")


if __name__ == "__main__":
    main()

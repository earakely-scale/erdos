"""Exact rational checks for the constants in NOTES.md."""

from fractions import Fraction as Q


def check_constants():
    tau_max = Q(1, 1001)
    variance_constant = Q(71, 50)
    assert (1000 + Q(1, 100)) * tau_max < 1
    assert 2 + Q(1, 100) + Q(1, 500) < variance_constant**2

    beta = Q(189, 1000)
    ramp_remainder = (
        beta
        - Q(1, 499)
        - Q(1, 6)
        - Q(1, 100 * 499)
        - Q(1, 6 * 1000**2)
        - Q(1, 200000 * 499**2)
    )
    ramp_radical_squared = (
        (variance_constant / (1 - tau_max)) ** 2
        * (Q(1, 10) + Q(1, 200 * 499))
        / 499
    )
    assert ramp_remainder > 0
    assert ramp_remainder**2 > ramp_radical_squared

    local_remainder = (
        (1 - 2 * tau_max) * (Q(1, 2) - Q(1, 100 * 499)) - Q(4621, 10000)
    )
    assert local_remainder > 0
    assert local_remainder**2 > variance_constant**2 / (3 * 499)

    a = Q(462, 1000)
    assert a == Q(4621, 10000) - Q(1, 10000)
    assert a**2 > beta
    assert 1000 * beta * a / (a**2 - beta) < 3600

    assert Q(33, 64) * Q(1, 2**8020) < tau_max
    assert 4000 * Q(119, 256) > 3600 * Q(33, 64)
    assert 4000 * 3 < 2**14
    assert 2 * 4000 + 14 - 8020 == -6

    print("Exact stability and percolation constant checks passed.")


if __name__ == "__main__":
    check_constants()

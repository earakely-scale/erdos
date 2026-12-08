"""Exact endpoint arithmetic for the changes to upper-slope's 47/50 row."""

from fractions import Fraction as F
from math import ceil


def log_bounds(x):
    """Bounds on log(1+x) in Gap78.Parameters.log_cubic_bounds."""
    assert 0 <= x < 1
    cubic = x - x**2 / 2 + x**3 / 3
    remainder = x**4 / (1 - x)
    return cubic - remainder, cubic + remainder


def main():
    w = F(2**14)
    m = w**16
    delta, beta, rho = F(31099, 256000), F(243, 1000), F(1, 160)
    q, eta = 1 - delta, F(1, 1600)
    kappa = q + F(1, 400)
    assert 2 * delta == beta - rho**2
    assert kappa**2 < F(47, 50)**2 * q
    assert kappa - 48 / w**2 >= q + eta and 52 / w**2 < eta / 2
    for u, cap in ((w**4, 6*w**18), (w**2, 4*m)):
        level = ceil(3*u/2)
        assert level <= 2*u and (12/u)*level >= 18
        assert 16*level**2 <= cap
    # Use the same upper bounds L₁ ≤ 2w⁴, L₂ ≤ 2w² as upper-slope.
    outer = 256/w**4 + 8*(601/w**12 + 8/w**2) + 7680/w**3 + 4800/w**2
    assert outer < F(1, 4)
    assert 39 * 6**3 * 2 <= 160**2 and 39 * 4**3 * 2 <= 80**2
    radius = 2*delta/eta + rho
    peak = F(9410, 93)
    # Direct uniform bound for E(R)/R using 1/R ≤ 1 and R ≤ radius.
    error = peak * (1536/w**4 + 8*(1/w**14 + 3600/w**10 + 8/w**2)
                    + radius*(7680/w**7 + 6656/w**10 + 2/w**16))
    assert error < 2 * eta * (1 - rho)
    log_m = 224 * F(7, 10)
    log_M = 2 * log_m
    count = ((122 + F(105, 4)*log_m)/w**2
             + (4/m + 4*log_M/w**12)*log_M)
    # The Lean proof uses enclosing rationals for the two log values.
    tilt_log, _ = log_bounds(F(1, 55))
    _, moment_log = log_bounds(q/55)
    assert F(18018421, 10**9) <= tilt_log
    assert moment_log <= F(15846938, 10**9)
    tail = ((kappa - 48/w**2) * F(18018421, 10**9)
            - (1+eta) * F(15846938, 10**9))
    assert count < F(1, 60000) < tail
    print("count < 1/60000 < fixed-tilt rate")
    print(f"count <= {count}")
    print(f"fixed-tilt rate >= {tail}")
    print(f"upper bounds: count < {ceil(count*10**10)}/10^10, "
          f"incidence error/allowance < {ceil(error/(2*eta*(1-rho))*10**6)}/10^6")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    main()

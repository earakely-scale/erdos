"""Exact thresholds for 77/78 and 79/80 from the K=7 cover. Run with python3 -B.

Composition (NOTES.md): the three fixed-threshold passes of ../upper-threshold/
with the K=7 grid of ../upper-smaller-k2/ in the final pass, Theorem 5 of
../upper-deletion-constant/ inside each output, and Lemma 2 of
../upper-threshold/ with the tilt chosen per graph class.  All comparisons
are exact rationals or outward-rounded logarithms and radicals; floats only
propose tilts and subdivision points.
"""

import math
from dataclasses import dataclass
from fractions import Fraction as Q
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
UT = run_path(str(HERE.parent / "upper-threshold" / "check.py"))
log_bounds, root_bounds = UT["log_bounds"], UT["root_bounds"]
R, KAPPA, MASS_LOSS = UT["R"], UT["KAPPA"], UT["MASS_LOSS"]
CUTOFF, MISSED, OUTSIDE, ROUNDING = (UT["CUTOFF"], UT["MISSED"], UT["OUTSIDE"],
                                     UT["ROUNDING"])

# Final pass: the K=7 grid of upper-smaller-k2 (s, kernel, certified margin).
S = Q(7999, 1000)
W0 = Q(7, 10) / 5 + Q(3, 10) * 24          # W(0) = (1-beta)/H + beta*q = 7.34
GRID_MARGIN = Q(14, 1000) + Q(1, 1000)      # certificate exceeds R + 15/1000
# Theorem 5 of upper-deletion-constant (valid for m >= 2^256).
THM5_LOG2_M = 256
LAMBDA0 = Q(4, 10**6)
LAMBDA_STAR = Q(7, 96 * R)


@dataclass(frozen=True)
class Cuts:
    degree: int
    triples: int
    quadruples: int
    heavy: Q
    beta: Q


PASSES = (
    Cuts(10**12, 10**26, 10**40, Q(100), Q("1.14")),
    Cuts(10**12, 10**26, 10**40, Q(100), Q("0.51")),
    Cuts(10**12, 10**26, 10**40, Q(1000), Q("0.26")),
)
TESTS = ((Q(9, 8), 6), (Q(1, 2), 6), (S / R, 2))   # (t_i, C_*)


def retention(den):
    return (KAPPA * den / (den - 1))**2


def lemma2_rate(q, y, alpha, n, record, upper):
    """Lower (upper=False: lower bound) on kappa log y - record log y - alpha L_a - n L_n."""
    d = 1 - q
    A, B = d + q * y, d * d + (1 - d * d) * y
    assert A * A > B > A
    lo = not upper
    return ((KAPPA - record) * log_bounds(y)[0 if lo else 1]
            - alpha * log_bounds(A * A / B)[1 if lo else 0]
            - n * log_bounds(B / A)[1 if lo else 0])


def best_tilt(q, alpha, n):
    """Float search for a good tilt, returned as a rational."""
    d = 1 - q
    al, nn, k = float(alpha), float(n), float(KAPPA)

    def f(t):
        y = 1 + t
        A, B = d + q * y, d * d + (1 - d * d) * y
        A, B = float(A), float(B)
        return k * math.log(y) - al * math.log(A * A / B) - nn * math.log(B / A)
    lo, hi = 1e-9, 0.5
    for _ in range(200):
        a, b = lo + (hi - lo) / 3, hi - (hi - lo) / 3
        if f(a) < f(b):
            lo = a
        else:
            hi = b
    return 1 + Q(round(lo * 10**12), 10**12)


def costs(N, q):
    """Upper bounds: cover residuals (6),(7),(8') and the normalised log count."""
    M = N * q.denominator // q.numerator
    m = root_bounds(Q(M), 2)[0]            # lower bound for m
    assert m >= 2**THM5_LOG2_M and m >= 10**14 * R**2 and 1 / m < ROUNDING
    root_m = root_bounds(m, 2)[0]
    up = lambda x: log_bounds(x)[1]
    # Section 1 of upper-threshold: initial fingerprint (H_0 increasing in p).
    p = root_bounds(Q("2.01") * R * up(4 * root_bounds(Q(M), 2)[1] / MISSED)
                    / (CUTOFF * m), 3)[1]
    assert p < Q(1, 1000)
    fp = Q(97, 100) * p
    count = fp * (1 + up(root_bounds(Q(M), 2)[1] / fp))
    outsiders, residuals = OUTSIDE, []
    for i, (cuts, (t, shared)) in enumerate(zip(PASSES, TESTS, strict=True)):
        D, P, T, V, h, beta = (cuts.degree, 2 * cuts.degree, cuts.triples,
                               cuts.quadruples, cuts.heavy, cuts.beta)
        assert D >= 3 and T > P and V > 2 * T
        insert = Q(D + P, T) + Q(3 * T + (P + 3) * (D + P), V)
        assert insert < 1
        before = (Q(1, D) + insert) / (1 - insert)
        after = (Q(1, D) + Q(P, T) + Q(2 * T + (P + 3) * P, V)) / (1 - insert)
        theta = 2 * (beta * h / (h**2 - 2 * beta))**2
        nxt = t + theta + ROUNDING
        assert h**2 > 2 * beta and nxt < min(beta, outsiders)
        assert root_bounds(2 * beta, 2)[1] + beta * root_bounds(1 + beta, 2)[1] < shared
        f = before * outsiders - after * nxt          # record bound at x = O_i
        assert 0 < f < KAPPA
        # Count of pass transcripts: width w <= c_+ O_{i-1}, rho = c_+ O_{i-1}/n_i.
        w = before * outsiders
        n_i = KAPPA + outsiders + ROUNDING
        rho = w / n_i
        assert 0 < rho < 1
        count += w * (1 + up(1 / rho))
        discarded = ((4 * h * beta * D + shared) / root_m
                     + beta * (17 * D + 2 * V + 12 * T + 2) / m)
        missing = max(Q(0), R * f - MASS_LOSS)
        assert R * f < MASS_LOSS and missing == 0   # no padding needed in any pass
        if i == 0:
            residuals.append(2 + 1 / m + discarded - (KAPPA - f) * (t + KAPPA - f))
        elif i == 1:
            residuals.append((2 + t) * missing
                             + R**2 * (Q(3, 32) + Q(1, 4)) * (1 / m + discarded)
                             - Q(172, 1000))
        else:
            residuals.append((2 + 2 * S / R) * missing
                             + R**2 * W0 * (1 / m + 2 * discarded) - GRID_MARGIN)
        outsiders = nxt
    a = KAPPA + outsiders + ROUNDING
    # Theorem 5 (upper-deletion-constant): pair count, record, interval bound.
    log_m = up(m)
    m532 = root_bounds(root_bounds(root_bounds(root_bounds(root_bounds(
        m, 2)[0], 2)[0], 2)[0], 2)[0], 2)[0]           # <= m^(1/32), lower bound
    inv_m532 = 1 / m532                                  # >= m^(-1/32)
    count += 24 * inv_m532**5 * (1 + Q(5, 16) * log_m)
    record = 64 * inv_m532**5
    alpha_max = 1 + 52 * inv_m532**4
    count += 4 * up(2 * root_bounds(Q(M), 2)[1]**2) / m   # (M+1)^3 sizes, exact size
    return residuals, count, a, record, alpha_max


def corners(a, alpha_max):
    """Graph classes: (alpha bound, size bound) covering every pair."""
    yield (1 - LAMBDA_STAR, a)                      # alpha <= (1-lambda*)m
    yield (alpha_max, min(a, 1 + 96 * LAMBDA0))     # alpha >= (1-lambda0)m


def interval_ok(q, lo, hi, a, record, budget, depth=0):
    """alpha/m in [1-hi, 1-lo] with lambda0 <= lo < hi <= lambda*: (7) at lambda=hi."""
    alpha, n = 1 - lo, min(a, 1 + 96 * hi)
    y = best_tilt(q, alpha, n)
    if lemma2_rate(q, y, alpha, n, record, False) > budget:
        return 1
    assert depth < 40, (lo, hi)
    mid = (lo + hi) / 2
    mid = Q(round(mid * 10**15), 10**15) if lo < Q(round(mid * 10**15), 10**15) < hi else mid
    return (interval_ok(q, lo, mid, a, record, budget, depth + 1)
            + interval_ok(q, mid, hi, a, record, budget, depth + 1))


def certify(den, N):
    q = retention(den)
    residuals, count, a, record, alpha_max = costs(N, q)
    assert all(r < 0 for r in residuals), residuals
    worst = None
    for alpha, n in corners(a, alpha_max):
        y = best_tilt(q, alpha, n)
        r = lemma2_rate(q, y, alpha, n, record, False)
        worst = r if worst is None else min(worst, r)
    assert worst > count, (float(worst), float(count))
    pieces = interval_ok(q, LAMBDA0, LAMBDA_STAR, a, record, count)
    return residuals, count, worst, a, pieces


def first_N(den):
    """Least N whose host size M = floor(N/q) reaches Theorem 5's m >= 2^256."""
    q = retention(den)
    target = 2**(2 * THM5_LOG2_M)
    N = (target * q.numerator + q.denominator - 1) // q.denominator
    while N * q.denominator // q.numerator >= target:
        N -= 1
    return N + 1


def check_obstruction(den):
    """Proposition 2: without (7), Lemma 2 + Markov gives no decay at alpha = m, n = a m."""
    q = retention(den)
    a_low = 1 + (S - 1) / R                  # every final container width is at least this
    mean = q * q + q * (1 - q) * a_low
    assert mean > KAPPA
    return mean - KAPPA


if __name__ == "__main__":
    for den in (78, 80):
        gap = check_obstruction(den)
        print(f"{den - 1}/{den}: q^2 + q(1-q)(1+6.999/32) - 31/32 = {float(gap):.6f} > 0 "
              f"(Proposition 2).")
        N = first_N(den)
        q = retention(den)
        assert (N - 1) * q.denominator // q.numerator < 2**512 <= N * q.denominator // q.numerator
        residuals, count, worst, a, pieces = certify(den, N)
        assert N < 2**512
        # Monotone in N: residuals and counts decrease in m (NOTES.md §4).
        print(f"{den - 1}/{den}: N0 = {N} < 2^512 (first N with floor(N/q) >= 2^512).")
        print(f"  q = {float(q):.9f}, a < {float(a):.9f}, cover residuals "
              f"{[f'{float(r):.3e}' for r in residuals]}")
        print(f"  log count / m <= {float(count):.3e}; endpoint rates >= {float(worst):.3e}; "
              f"[lambda0, lambda*] certified in {pieces} pieces", flush=True)

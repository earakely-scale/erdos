"""Exact two-tent grid certificate for the deletion mean in NOTES.md.

Run with Python 3 and NumPy. The potential and energy checks use integers.
"""

from fractions import Fraction

import numpy as np


MESH = 12
SPAN = 6 * MESH
CAP = 10 * SPAN
MIN_LENGTH = 150  # physical length 25/2
DEN = 576
DIAGONAL = 1728
ROW_SUM = DEN * MESH
UNIT = 2**16
ENERGY_DEN = DEN * (MESH * UNIT) ** 2
MARGIN = Fraction(1, 50)


def kernel(distance):
    """Numerators of W(d/12) at nonnegative integer distances."""
    return np.maximum(SPAN - distance, 0) + DIAGONAL * (distance == 0)


def window_sum(rows, width):
    prefix = np.empty((len(rows), rows.shape[1] + 1), dtype=np.int64)
    prefix[:, 0] = 0
    np.cumsum(rows, axis=1, out=prefix[:, 1:])
    return prefix[:, width:] - prefix[:, :-width]


def potential(charges):
    """Return 576 G times the integer charges, using two box convolutions."""
    padded = np.pad(charges, ((0, 0), (SPAN - 1, SPAN - 1)))
    return DIAGONAL * charges + window_sum(window_sum(padded, SPAN), SPAN)


def certify(length, blocks, seams=()):
    # Each block covers all centers between its two endpoints. The farther
    # endpoint gives a lower bound on the local term at every node.
    nodes = np.arange(length + 1, dtype=np.int64)
    lo, hi = np.asarray(blocks, dtype=np.int64).T
    distance = np.maximum(abs(nodes - lo[:, None]), abs(nodes - hi[:, None]))
    local = 75 * UNIT * kernel(distance)  # (25/4) times MESH in charge units
    target = ROW_SUM * UNIT
    charges = np.full(distance.shape, UNIT, dtype=np.int64)
    for _ in range(28):
        residual = target - potential(charges) - local
        charges = np.maximum(0, charges + residual // ROW_SUM)

    # Force a constant neighborhood at each cut that may later be stretched.
    # The post-repair check below verifies the plateau actually used.
    for cut in seams:
        charges[:, cut - 2 * SPAN : cut + 2 * SPAN + 1] = UNIT
    residual = np.maximum(0, target - potential(charges) - local)
    self_weight = DIAGONAL + SPAN
    charges += (residual + self_weight - 1) // self_weight

    if not np.all((0 <= charges) & (charges <= 4 * UNIT)):
        raise ArithmeticError("charge bound exceeded")
    value = potential(charges)
    if not np.all(value + local >= target):
        raise ArithmeticError("potential below one")
    for cut in seams:
        assert np.all(charges[:, cut - SPAN : cut + SPAN + 1] == UNIT)
        assert np.all(local[:, cut - SPAN : cut + SPAN + 1] == 0)

    energy = (charges * value).sum(axis=1)
    # Cast the scalar threshold only after evaluating it with Python integers.
    limit = int((Fraction(length, MESH) - 2 - MARGIN) * ENERGY_DEN)
    return energy <= limit


def check_grid():
    assert ROW_SUM == int(kernel(abs(np.arange(-SPAN, SPAN + 1))).sum())
    nodes = np.arange(2 * SPAN + 3, dtype=np.int64)
    sample = np.array([nodes % 7, 3 + nodes % 19], dtype=np.int64)
    direct = sample @ kernel(abs(nodes[:, None] - nodes))
    assert np.array_equal(potential(sample), direct)
    # Positive prefixes in both window sums and the final energy dot product
    # fit in int64. The second prefix has at most 2*CAP+SPAN+1 window sums.
    assert (2 * CAP + 2 * SPAN + 1) * SPAN * 4 * UNIT < 2**63
    assert (2 * CAP + 1) * (4 * UNIT) ** 2 * ROW_SUM < 2**63
    assert 4 * UNIT * ROW_SUM + 75 * UNIT * (DIAGONAL + SPAN) < 2**63
    centers = intervals = extensions = 0
    for length in range(MIN_LENGTH, 2 * CAP + 1):
        first, last = max(0, length - CAP), length // 2
        centers += last - first + 1
        if length >= CAP:
            # The right arm has length CAP. At the final length both arms do.
            cuts = [first + CAP // 2]
            if first == CAP:
                cuts.append(first - CAP // 2)
            assert certify(length, [(first, first)], cuts)[0], (length, first)
            first += 1
            intervals += 1
            extensions += 1
        step = MESH
        blocks = [(i, min(i + step - 1, last)) for i in range(first, last + 1, step)]
        while blocks:
            passed = certify(length, blocks)
            children = []
            for (lo, hi), ok in zip(blocks, passed):
                if ok:
                    intervals += 1
                else:
                    assert lo < hi, (length, lo)
                    mid = (lo + hi) // 2
                    children.extend(((lo, mid), (mid + 1, hi)))
            blocks = children
    expected = sum(max(0, CAP - max(left, MIN_LENGTH - left) + 1)
                   for left in range(CAP + 1))
    assert centers == expected == 254581 and extensions == CAP + 1
    print(f"{centers:,} reflected center/length cases in {intervals:,} blocks")
    print(f"{extensions:,} extensible cases, grid margin at least {MARGIN}")


def check_constants():
    s = Fraction(25, 2)
    kappa = Fraction(23, 25)
    assert s * (1 - kappa) == 1
    assert MARGIN > 2 * (1 - kappa) / MESH
    assert Fraction(95916630, 10**8) ** 2 < kappa < Fraction(95916631, 10**8) ** 2
    assert Fraction(98425098, 10**8) ** 2 < Fraction(31, 32) < Fraction(98425099, 10**8) ** 2
    print("slope 23/2; sqrt(23/25) in (0.95916630, 0.95916631)")


def check_old_crossover():
    kappa = Fraction(31, 32)
    b = (Fraction(6997, 1000) - 1) / 32
    root = Fraction("1.414213562373095048")
    step = Fraction(1, 10**18)
    assert root**2 < 2 < (root + step)**2
    c_lo, c_hi = (b * (96*(v-1) - 1)**2 / (95*96*144) for v in (root, root + step))
    left, right = Fraction(".964"), Fraction(".965")
    assert b / 95 < Fraction(1, 100)
    assert 1 + b - 2 * Fraction(96, 95) * b * right > 0
    # Derivatives in t and on the two sides of lambda=b/95, with slack.
    penalty = (1-left)**4 / 144
    assert left * (1-right) > penalty
    assert left * (96*(1-right) - 1) > 96 * penalty
    assert left**2 > penalty
    def mean(q, coefficient):
        return (1+b)*q - Fraction(96, 95)*b*q**2 - coefficient*q**2*(1-q)**4

    for coefficient_lo, coefficient_hi, q_lo, q_hi, result_lo, result_hi in (
        (0, 0, ".964096651616", ".964096651617", ".986623438006", ".986623438009"),
        (c_lo, c_hi, ".964096652018", ".964096652020", ".986623437800", ".986623437803"),
    ):
        q_lo, q_hi = Fraction(q_lo), Fraction(q_hi)
        assert left < q_lo < q_hi < right
        assert mean(q_lo, coefficient_lo) < kappa < mean(q_hi, coefficient_hi)
        assert Fraction(result_lo)**2 * q_hi < kappa**2 < Fraction(result_hi)**2 * q_lo
    print("Graph correction alone on the old width gives a limiting coefficient < 0.986623437803")


def check_finite_host():
    A = 401
    m, L, H = 2**512, 2**46, 2**434
    R = 1000
    s, tau = Fraction(25, 2), Fraction(2, 25)
    kappa, gamma = 1 - tau, Fraction(24, 25)
    q = (kappa / gamma) ** 2
    delta = 1 - q
    assert 1 + 4800 * tau <= 1 + 4992 * tau < A and m >= 10**14 / tau**2
    assert L >= 3 and L**2 <= m and Fraction(1, 2) < q < 1
    Q4 = A * m * L**3
    excess = 4 * Q4
    J = 2**331
    assert J**2 == 64**2 * m * L**3
    assert (J - 1) ** 2 >= 2 * excess and (J - 3) ** 2 >= 8 * Q4
    progressions = 2**16 * 2**(3 * 512 // 2 + 46 // 2)
    assert progressions**2 >= 39 * A**3 * m**3 * L
    assert 2 * 14 * m * J <= H**2
    window = (1 + Fraction(1, 10**7)) * (1 + Fraction(10**7 * (A*m + 2*excess), m**2))
    alpha_error = Fraction(1, 10**6)
    assert window < (1 + alpha_error)**2
    record = Fraction(32 * A, L)
    error = Fraction(25, 8) * (
        Fraction(3136 * m * J, H**2)
        + Fraction(14 * R * L * (1 + 300 * J + 8 * H), m)
        + Fraction(R**2 * (48 * progressions + 100 * Q4 + 2 * excess + A*m), m**2)
    )
    assert error < Fraction(4, 10000)
    assert error + 2 * (tau / MESH + R * record) < MARGIN
    assert 1 / tau == Fraction(MIN_LENGTH, MESH)
    lambda_min = Fraction(1, R)
    assert 1 + (s - 1) * tau < 2 and 1 + alpha_error + s * lambda_min < 2
    assert s * delta > 1
    mean = record + q * max(1 + (s * delta - 1) * tau,
                            1 + alpha_error + s * delta * lambda_min)
    z = Fraction(1, 10000)
    assert kappa - mean > Fraction(13, 100000) > z and z < 4 * delta

    log2_upper = Fraction(7, 10)
    assert 1 + log2_upper + log2_upper**2/2 + log2_upper**3/6 > 2
    log_M = 1024 * log2_upper
    p_upper = Fraction(1, 2**158)
    assert 3240000 * log_M / (tau * m) < p_upper**3
    log_outer = (2 * p_upper + Fraction(1, m)) * log_M
    log_pairs = record * (1 + (46 - 5) * log2_upper)
    log_mode = 3 * 512 * log2_upper / m
    assert log_outer + log_pairs + log_mode < Fraction(6, 10**9) < z**2 / (8 * delta)
    assert kappa**2 == gamma**2 * q
    print("N >= 2^1024: incidence error < 0.0004, mean gap > 0.00013")
    print("log((M+1) times pair count)/m < 6e-9; finite coefficient 24/25")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_constants()
    check_old_crossover()
    check_finite_host()
    check_grid()

"""Recompute the two unsigned-distance certificates in NOTES.md.

NumPy and SciPy propose charges. Every inequality used in the proof is
checked with Python integers or fractions after the charges are rounded.
"""

from dataclasses import dataclass
from fractions import Fraction as Q
from collections import Counter, defaultdict
from itertools import accumulate, combinations
from math import lcm

import numpy as np
from scipy.linalg import cho_factor, cho_solve, toeplitz


@dataclass(frozen=True)
class Row:
    R: int
    s: Q
    mesh: int
    width_steps: int
    beta: Q
    c: Q
    K: Q


# Heights of the left endpoint weight, spaced half a coordinate unit apart.
# The right endpoint uses the reflected function.
PROFILE = (1000, 825, 665, 515, 390, 275, 175, 85, 5, 0)
ROWS = tuple(Row(R, Q("9.749"), 24, 168, Q(".32"), Q(".013"), Q("8.75"))
             for R in (100, 135, 32))

SCALE = 2**32
MASS_ERROR = Q(1, 10**5)
COUNT_ERROR = Q(14, 1000)
M0 = 2**240
AMBIGUOUS = Q(1, 1250)


def profile_nodes(mesh):
    interval = mesh // 2
    assert mesh % 2 == 0 and PROFILE[-1] == 0
    assert all(1000 >= a >= b >= 0 for a, b in zip(PROFILE, PROFILE[1:]))
    values = [a*(interval-j) + b*j
              for a, b in zip(PROFILE, PROFILE[1:]) for j in range(interval)]
    return values + [0], 1000*interval


def tent_product(charges, span, slope, diagonal):
    """Multiply the integer grid matrix by charges, with zero extension."""
    n = len(charges)
    prefix = [0, *accumulate(charges)]
    current = sum((span - k) * a for k, a in enumerate(charges[:span]))
    result = []
    for j, a in enumerate(charges):
        result.append(slope * current + diagonal * a)
        right = prefix[min(n, j + span + 1)] - prefix[j + 1]
        left = prefix[j + 1] - prefix[max(0, j + 1 - span)]
        current += right - left
    return result


def max_overlap(values, envelope):
    """Maximum correlation with any translate of either oriented envelope."""
    # Object arrays retain Python's arbitrary-precision integer products.
    p = np.array(values, dtype=object)
    e = np.array(envelope, dtype=object)
    return int(max(np.convolve(p, e).max(), np.convolve(p, e[::-1]).max()))


def rounded_charges(positions, scores, center, factor, one, tangent, mass):
    z = scores[abs(positions - center)]
    gz = cho_solve(factor, z)
    initial = one * ((mass + gz.sum()) / one.sum()) - gz
    a = initial
    active = np.flatnonzero(a < -1e-9)
    for _ in range(8):
        if not active.size:
            break
        a = initial - tangent[:, active] @ np.linalg.solve(
            tangent[np.ix_(active, active)], initial[active])
        negative = np.flatnonzero(a < -1e-8)
        if not negative.size:
            break
        active = np.union1d(active, negative)
    return [round(float(value) * SCALE) for value in a]


def check_cover(row):
    R, s, q, span, beta, c, K = (
        row.R, row.s, row.mesh, row.width_steps, row.beta, row.c,
        row.K)
    n = R * q + 1
    profile, profile_scale = profile_nodes(q)
    strip = len(profile) - 1
    assert 0 < beta < 1 and c > 0 and 0 < strip < span
    assert 2 * (span + strip) < R * q
    assert 1 < s < R and s - 1 + AMBIGUOUS + Q(R, M0) < K
    initial_size = 5 if R == 32 else 2
    max_outsiders = Q(1, 3) if R == 32 else Q(1, 10)
    heavy = 18 if R == 32 else 12
    discarded = 183 if R == 32 else 49
    assert (s + AMBIGUOUS)/R + Q(1, M0) < max_outsiders
    maps = 3*max_outsiders*(1+max_outsiders)
    assert (maps**2 / heavy**4) * R < AMBIGUOUS
    if R == 32:
        assert 1 + Q(2*62, R) < initial_size
    weights = [(1 - beta) * q * max(0, span - d) / span**2
               for d in range(n)]
    weights[0] += beta * q
    assert (2 * sum(weights) - weights[0]) / q == 1
    scores = [s * min(w, w / 2 + c) for w in weights]
    upper_v = [min(c, weights[max(0, d - 1)] / 2) for d in range(n)]
    denominator = lcm(*(v.denominator for v in weights + scores + upper_v))
    slope = int(denominator * weights[span - 1])
    diagonal = int(denominator * beta * q)
    assert all(denominator * w == slope * max(0, span - d)
               + (diagonal if d == 0 else 0) for d, w in enumerate(weights))
    iz = [int(denominator * z) for z in scores]
    iv = [int(denominator * v) for v in upper_v]
    envelope = [profile[0], profile[0], *profile]
    norm_loss = (s*c)**2 * sum(v*v for v in envelope) / (beta*q*profile_scale**2)

    factor = cho_factor(toeplitz(np.asarray(weights, dtype=float)), lower=True)
    one = cho_solve(factor, np.ones(n))
    tangent = cho_solve(factor, np.eye(n)) - np.outer(one, one) / one.sum()
    positions = np.arange(n)
    float_scores = np.asarray(scores, dtype=float)
    worst = None
    for i in range((n - 1) // 2 + 1):
        a = rounded_charges(positions, float_scores, i, factor, one, tangent, R - 1)
        product = tent_product(a, span, slope, diagonal)
        level = Q(min(iz[abs(j-i)] * SCALE + p for j, p in enumerate(product)),
                  denominator * SCALE)
        assert level > 0
        energy = Q(sum(b*p for b, p in zip(a, product, strict=True)),
                   denominator * SCALE**2)
        local = [max(0, a[j]) * iv[abs(j-i)]
                 for j in range(max(0, i-span-1), min(n, i+span+2))]
        overlap = Q(max_overlap(local, envelope), SCALE * denominator * profile_scale)
        psi = Q(profile[i], profile_scale) if i <= strip else Q(0)
        margin = (2*(R-1-MASS_ERROR)*level - energy - 2*s*overlap - norm_loss
                  + 2*c*s**2*psi - R - 2*c*s**2 - COUNT_ERROR)
        if worst is None or margin < worst[0]:
            worst = (margin, i)

    margin, node = worst
    print(f"R={R}, s={s}, {R*q//2+1} centers, least certified margin "
          f">= {(1000*margin).__floor__()}/1000 at node {node}", flush=True)
    assert margin > Q(4 if R == 32 else 5, 1000) and node == 12
    assert Q(32*initial_size*R, 2**30) < MASS_ERROR
    assert 1 + Q(1, 2**30) < Q(101, 100)
    # 13e + 6m^(3/2) + 48Q4 + 2b + 4H0*e, divided by m^(15/8).
    edges = initial_size*Q(101, 200)
    quads = initial_size*Q(101, 100)**3
    assert (13*edges/2**180 + Q(6, 2**90)
            + 48*quads/2**120 + Q(2, 2**210) + 4*heavy*edges) < discarded
    # The graph error, the Sidon diagonal, and rounding b up to the next integer.
    b_error = Q(R, M0)
    assert (R**2 * weights[0] * (Q(1, M0) + Q(2*discarded, 2**30))
            + 2*c*b_error*(2*s+b_error)) < COUNT_ERROR


def check_small_cases():
    # Compare the two integer recurrences to their definitions.
    charges = [-5, 4, -1, 0, 6, 2, 3, -7, 2]
    for span in (1, 2, 4, 8):
        product = tent_product(charges, span, 3, 5)
        assert product == [5*a + 3*sum(b*max(0, span-abs(i-j))
                                       for j, b in enumerate(charges))
                           for i, a in enumerate(charges)]
    e = [5, 5, 5, 4, 2, 0]
    assert max_overlap(charges, e) == max(
        sum(value*e[sign*(j-k)] for j, value in enumerate(charges)
            if 0 <= sign*(j-k) < len(e))
        for sign in (-1, 1) for k in range(-len(e), len(charges)+len(e)))

    # Exhaust the common-rounding identity on a rational mesh.
    w = [Q(3), Q(1), Q(2, 3), Q(1, 7), Q(0)]
    for x in range(22):
        for y in range(22):
            d, rem = divmod(abs(x-y), 7)
            expected = ((7-rem)*w[d] + rem*w[d+1])/7
            assert sum(w[abs((x+r)//7-(y+r)//7)] for r in range(7))/7 == expected

    # Check the partner description against all equal-distance pairs in
    # reflected and translated copies. Both types of double occur.
    seed = (2000, 2010, 2035, 2087)
    differences = {b-a for a, b in combinations(seed, 2)}
    assert len(differences) == len(seed)*(len(seed)-1)//2
    for sign, outsiders in (
        (-1, {5000-a for a in seed}),
        (1, {a+d for a in seed for d in (-500, 500)}),
    ):
        sums = Counter(x+a for x in outsiders for a in seed)
        diffs = Counter(x-a for x in outsiders for a in seed)
        maps = {(-1, t) for t, count in sums.items() if count >= len(seed)}
        maps.update((1, offset) for t, count in diffs.items()
                    if count >= len(seed) for offset in (t, -t))
        by_distance = defaultdict(list)
        labels = {}
        for x in outsiders:
            (label,) = [g for g in maps if g[0]*x+g[1] in seed]
            labels[x] = label
            for a in seed:
                d = abs(x-a)
                if d not in differences and a != label[0]*x+label[1]:
                    by_distance[d].append((x, a))
        assert max(map(len, by_distance.values())) == 2
        for pairs in by_distance.values():
            if len(pairs) == 2:
                for (x, a), (y, b) in (pairs, pairs[::-1]):
                    slope, offset = labels[x]
                    assert slope == sign and (slope*a+offset, slope*x+offset) == (y, b)
    print("Integer grid, common rounding, translation and reflection checks passed.",
          flush=True)


def check_deletion(row, power, gap, z):
    R, sigma, K = row.R, Q(1, row.R), row.K
    slack = Q(1, 10**9)
    m0 = 2**power
    assert m0 >= M0 and power in (240, 360)
    delta = (sigma + gap) / (1 - K*sigma)
    keep = 1 - delta - slack
    assert 0 < delta < Q(1, 2) < keep < 1 and 1 + K*sigma < 2
    assert delta - sigma - K*sigma*delta == gap
    if R == 32:
        assert sigma / (1-K*sigma) == Q(4, 93)
        assert (1-sigma)**2 / (1-Q(4, 93)) == Q(31, 32)**2 * Q(93, 89)
    assert m0*sigma**2 >= 10**14
    # The cubic Taylor lower bound for exp(7/10) proves log 2 < 7/10.
    log2 = Q(7, 10)
    assert 1 + log2 + log2**2/2 + log2**3/6 > 2
    assert 3240000 * R < 1000**3 and 1000**4 == 10000**3
    first_cover = Q(2*1000*10000, 2**(power//3)) + Q(2*power, m0)
    initial_size = 5 if R == 32 else 2
    refinement = Q(32*initial_size, 2**(power//8)) * (1 + (power//8 - 5)*log2)
    deletion = Q(96*power, 2**(power//4))
    assert first_cover + refinement + deletion < z*z - Q(1, 10**14)
    assert Q(52, 2**(power//8)) + Q(64, 2**(power//4)) + z < gap
    assert Q(m0, 10**14) > 2 and slack**2*m0**2 > 16 and slack*m0**2 >= 2
    d = 2
    while (1-sigma)**2 >= (1-Q(1, d))**2 * keep:
        d += 1
    print(f"R={R}, K={K}, N>=2^{2*power}, strict saving 1/{d}", flush=True)
    denominators = {(100, 240): 254, (100, 360): 221,
                    (135, 240): 347, (135, 360): 290,
                    (32, 240): 118, (32, 360): 103}
    assert d == denominators[R, power]


if __name__ == "__main__":
    check_small_cases()
    for parameters in ROWS:
        check_cover(parameters)
        if parameters.R == 32:
            check_deletion(parameters, 240, Q(17, 10000), Q(167, 100000))
            check_deletion(parameters, 360, Q(13, 10**6), Q(12, 10**6))
        else:
            check_deletion(parameters, 240, Q(106, 100000), Q(1055, 10**6))
            check_deletion(parameters, 360, Q(74, 10**7), Q(73, 10**7))

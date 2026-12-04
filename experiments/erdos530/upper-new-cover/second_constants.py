#!/usr/bin/env python3
"""Second, independent exact check of the side conditions and final constants of
upper-new-cover/NOTES.md (sections 1-3 and 5).  Rational arithmetic only.

Written from the text of NOTES.md; it does not import or copy check.py or
verify_independent.py.  Every assertion is commented with the line of the note it checks.
"""
from fractions import Fraction as Fr

S = Fr(9749, 1000)
EPS = Fr(1, 1250)
C = Fr(13, 1000)
Q, H, BETA = 24, 7, Fr(8, 25)
W0 = (1 - BETA) / H + BETA * Q          # W(0): broad tent height + narrow tent height
K = Fr(35, 4)
ETA = Fr(1, 10 ** 9)
LOG2_UP = Fr(7, 10)

# log 2 < 7/10: the cubic Taylor polynomial of exp at 7/10 already exceeds 2.
x = LOG2_UP
assert 1 + x + x ** 2 / 2 + x ** 3 / 6 > 2

ROWS = {            # R: (A0, b_*, h0, D0)
    100: (2, Fr(1, 10), 12, 49),
    135: (2, Fr(1, 10), 12, 49),
    32: (5, Fr(1, 3), 18, 183),
}

def pow2(m_exp, num, den):
    """m0 ** (-num/den) for m0 = 2 ** m_exp, exactly (the exponent must be an integer)."""
    e = m_exp * num
    assert e % den == 0
    return Fr(1, 2 ** (e // den))

print('sections 1-3, at m >= m0 = 2^240 (all left sides decrease in m)')
P0 = 240
for R, (A0, bstar, h0, D0) in ROWS.items():
    tau = Fr(1, R)
    # host condition m >= 10^14 R^2 of the initial covers
    assert 2 ** P0 >= 10 ** 14 * R * R
    # initial container size: smaller-k rows give (1 + K tau) m with K = 37.5, 35.9; R = 32: 1 + 124/32
    n_coef = {100: 1 + Fr(375, 10) / 100, 135: 1 + Fr(359, 10) / 135, 32: 1 + Fr(124, 32)}[R]
    assert n_coef <= A0
    # L = ceil(m^(1/8)) <= (101/100) m^(1/8) and rho = 32/L < 1 need m^(1/8) >= 100
    assert 2 ** (P0 // 8) >= 100
    # |F| <= 32 n / L (in fact 15 n / L): yes counts n/L, n/L, 2n/L, 2n/L, 6n/L, pairs record two
    assert 1 + 2 * 1 + 2 + 2 * 2 + 6 <= 32
    # Q4 <= n (L^3/4 + 2 L^2) <= n L^3 needs L >= 8/3
    # discarded incidences, divided by m^(15/8):
    e_c = Fr(101, 200) * A0                       # e <= e_c m^(9/8)
    q4_c = A0 * Fr(101, 100) ** 3                 # Q4 <= q4_c m^(11/8)
    total = (13 * e_c * pow2(P0, 3, 4)            # e + 6e + 6e, m^(9/8 - 15/8)
             + 6 * pow2(P0, 3, 8)                 # 2 m^(3/2) + 4 m^(3/2)
             + 48 * q4_c * pow2(P0, 1, 2)         # 24 Q4 twice
             + 2 * bstar * pow2(P0, 7, 8)         # 2 b
             + 4 * h0 * e_c)                      # 4 H0 e, H0 = h0 m^(3/4)
    assert total < D0, (R, total)
    # the two Cauchy-Schwarz constants used above: m sqrt(2 b) <= 2 m^(3/2), b sqrt(|S|+b) <= 4 m^(3/2)
    assert 2 * bstar <= 4 and bstar ** 2 * (1 + bstar) <= 16
    # B0 of size ceil((s+eps) tau m) fits below b_* m
    assert (S + EPS) * tau + pow2(P0, 1, 1) <= bstar
    # set aside J^2 m / h0^4 < eps tau m
    J = 3 * bstar * (1 + bstar)
    assert J * J / h0 ** 4 < EPS * tau
    # mass of nu at least R - 1 - 10^-5
    assert 32 * A0 * R * pow2(P0, 1, 8) <= Fr(1, 10 ** 5)
    # error in (1) after replacing s' by s
    err = (R * R * W0 * (pow2(P0, 1, 1) + 2 * D0 * pow2(P0, 1, 8))
           + 2 * C * R * pow2(P0, 1, 1) * (2 * S + R * pow2(P0, 1, 1)))
    assert err <= Fr(14, 1000), (R, float(err))
    # endpoint pieces: supports [0, 9/2] and [R - 9/2, R] are more than 2H apart
    assert R - 9 > 2 * H
    # final size: s + eps - 1 + R/m < 35/4
    assert S + EPS - 1 + R * pow2(P0, 1, 1) < K
    print(f'  R={R}: discards {float(total):.4f} < {D0}; set-aside ratio '
          f'{float(J * J / h0 ** 4 / (EPS * tau)):.4f} < 1; error in (1) {float(err):.6f} <= 0.014')

print('section 5')
TABLE = [           # (rows, P, g, z0, {R: d})
    ((100, 135), 240, Fr(106, 100000), Fr(1055, 10 ** 6), {100: 254, 135: 347}),
    ((100, 135), 360, Fr(74, 10 ** 7), Fr(73, 10 ** 7), {100: 221, 135: 290}),
    ((32,), 240, Fr(17, 10000), Fr(167, 100000), {32: 118}),
    ((32,), 360, Fr(13, 10 ** 6), Fr(12, 10 ** 6), {32: 103}),
]
for rows, P, g, z0, dens in TABLE:
    for R in rows:
        A0 = ROWS[R][0]
        tau = Fr(1, R)
        delta = (tau + g) / (1 - K * tau)
        u = 1 - delta - ETA
        assert 0 < delta < Fr(1, 2) < u < 1
        assert 1 + K * tau < 2                               # |C| <= 2m for the deletion theorem
        # (1 - 2 delta) + delta (1 + K tau) = 1 - tau - g
        assert (1 - 2 * delta) + delta * (1 + K * tau) == 1 - tau - g
        e_m = 52 * pow2(P, 1, 8) + 64 * pow2(P, 1, 4)
        assert e_m + z0 < g
        # upper bounds at m0 = 2^P using log 2 < 7/10
        logm = P * LOG2_UP
        assert 3240000 * R < 1000 ** 3                       # (3240000 R)^(1/3) < 1000
        assert 2 * logm < 1000                               # so (2 log m0)^(4/3) < 10000
        t1 = 2 * 1000 * 10000 * pow2(P, 1, 3)
        t2 = 2 * logm * pow2(P, 1, 1)
        assert P % 8 == 0 and P // 8 > 5 and 2 ** (P // 8) > 32
        t3 = 32 * A0 * (1 + (Fr(P, 8) - 5) * LOG2_UP) * pow2(P, 1, 8)
        pm = 96 * pow2(P, 1, 4) * logm
        # monotonicity ranges: log m0 >= P/2 exceeds d/a = 4 for t1 and pm, 1 for t2
        assert Fr(P, 2) > 4
        Bm = t1 + t2 + t3
        assert Bm + pm < z0 * z0 - Fr(1, 10 ** 14), (R, P)
        d = dens[R]
        assert (1 - tau) ** 2 < (1 - Fr(1, d)) ** 2 * u
        tight = not ((1 - tau) ** 2 < (1 - Fr(1, d - 1)) ** 2 * u)
        # Chebyshev: eta N >= 2 and 4/(eta^2 N) < 1/4 for N >= 2^(2P); union bound 10^-14 m > log 4
        N0 = 2 ** (2 * P)
        assert ETA * N0 >= 2 and 4 / (ETA ** 2 * N0) < Fr(1, 4)
        assert Fr(2 ** P, 10 ** 14) > 2
        print(f'  R={R} N>=2^{2 * P}: delta={float(delta):.8f} e_m+z0={float(e_m + z0):.3e} < g={float(g):.3e}; '
              f'B_m+P_m/m={float(Bm + pm):.3e} < z0^2-1e-14={float(z0 * z0) - 1e-14:.3e}; '
              f'd={d} ok (d-1 fails with these g, z0: {tight})')

# limiting coefficient of the corollary: delta -> tau / (1 - K tau) = 4/93 at tau = 1/32
tau = Fr(1, 32)
delta = tau / (1 - K * tau)
assert delta == Fr(4, 93)
assert (1 - tau) ** 2 / (1 - delta) == Fr(31, 32) ** 2 * Fr(93, 89)
print('  corollary: (1-tau)/sqrt(1-delta) = (31/32) sqrt(93/89) at tau=1/32, delta=4/93; '
      f'numerically {float((1 - tau) ** 2 / (1 - delta)) ** 0.5:.6f}')
print('all checks passed')

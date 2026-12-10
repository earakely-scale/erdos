"""Exact arithmetic for the remarks on the upper endpoint in NOTES.md §2 and §5 (stdlib only).

1. The slope that a gain beta gives, s = 1/delta with delta = (beta - rho^2/R_min)/2 and
   rho = 1/480 (Theorem 5'').  The exact bound beta <= BETA_W that cx-brisk-tern evaluated
   from cx-north-wren's primal witness (n = 288, i = 19, g = id; the witness itself is not
   re-run here) gives s > 7.3565274424 with R_min = 6/5, i.e. for a certificate from n = 288.
2. The counting test T(x, b) = x^2 + b(2x - (5/2)(1 + xi - x)) > 2 + xi^2 of upper-slope2 (2),
   as in slope3's check_global_count, at x = 1 - b/s, s = 7.3565 and xi = 1/1024: it holds on
   the whole range 4/5 <= b <= 1 (the margin is a concave quadratic in b, so its endpoint
   values bound it), with margins above 0.00088665 at b = 4/5 and 0.13246 at b = 1
   (cx-brisk-tern's numbers).  With slope3's xi = 1/128 it fails at b = 4/5.  The three other
   asserts of check_global_count (side_conditions below) also hold, here and in item 3.
3. The slope that beta = 2721/10000 would give with the split moved to b = 4/5, that is
   R_min = 5/4 (lengths n >= 300).  Whether the energy certificate holds at that gain for
   every n in [300, 1536] is NOT checked here: probe_beta_split.log only probes the
   reflected centers at n = 300..319 (exploration).
"""

from fractions import Fraction as F

RHO = F(1, 480)
BETA_W = F(2384992974839470224112553, 8772516425957136320692224)


def slope(beta, r_min):
    return 2 / (beta - RHO**2 / r_min)


def margin(s, b, xi):
    x = 1 - b / s
    return x * x + b * (2 * x - F(5, 2) * (1 + xi - x)) - (2 + xi**2)


def side_conditions(s, xi):
    """The three other asserts of slope3's check_global_count, with DELTA = 1/s, Q = 1 - DELTA:
    the row x = 43/50, b = 1; 2Q - (5/2)(1 + xi - Q) > 0; DELTA^2 - (9/2)DELTA < 0."""
    d = 1 / s
    q = 1 - d
    m43 = F(43, 50)**2 + (2 * F(43, 50) - F(5, 2) * (1 + xi - F(43, 50))) - (2 + xi**2)
    return m43 > 0 and 2 * q - F(5, 2) * (1 + xi - q) > 0 and d * d - F(9, 2) * d < 0


def main():
    # 1. The shipped slope and the witness ceiling, both with R_min = 6/5 (n >= 288).
    assert slope(F(2716, 10000), F(6, 5)) == F(69120000, 9386371)
    s_w = slope(BETA_W, F(6, 5))
    assert F(73565274424, 10**10) < s_w < F(73565274425, 10**10)
    assert BETA_W < F(271871019, 10**9)
    print(f"witness: beta <= {float(BETA_W):.12f}, slope >= {float(s_w):.10f} for n >= 288")

    # 2. Counting test on 4/5 <= b <= 1 at s = 7.3565, xi = 1/1024.
    s, xi = F(73565, 10000), F(1, 1024)
    # margin(s, b, xi) is a quadratic in b with leading coefficient 1/s^2 - 9/(2s) < 0.
    lead = 1 / s**2 - F(9, 2) / s
    assert lead < 0
    b0, b1, bm = F(4, 5), F(1), F(9, 10)
    m0, m1, mm = margin(s, b0, xi), margin(s, b1, xi), margin(s, bm, xi)
    # second difference of the quadratic on the step 1/10 equals 2*lead/100
    assert m0 - 2 * mm + m1 == 2 * lead * F(1, 10)**2
    assert m0 > F(88665, 10**8) and m1 > F(13246, 10**5)
    assert margin(s, b0, F(1, 128)) < 0
    assert side_conditions(s, xi)
    print("side conditions of check_global_count (x = 43/50 row, Q row, DELTA row) hold at "
          "s = 7.3565, xi = 1/1024")
    print(f"counting test at s = 7.3565, xi = 1/1024: margin {float(m0):.10f} at b = 4/5, "
          f"{float(m1):.10f} at b = 1, concave in between; with xi = 1/128 at b = 4/5: "
          f"{float(margin(s, b0, F(1, 128))):.6f}")

    # 3. The slope at beta = 2721/10000 with R_min = 5/4 (n >= 300).
    s_split = slope(F(2721, 10000), F(5, 4))
    assert s_split < F(73504, 10000) < s_w
    assert 1 / s_split**2 - F(9, 2) / s_split < 0  # concave in b again
    assert margin(s_split, b0, xi) > 0 and margin(s_split, b1, xi) > 0
    assert side_conditions(s_split, xi)
    print(f"beta = 2721/10000, R_min = 5/4: slope = {s_split} ~ {float(s_split):.6f}; "
          f"counting margins {float(margin(s_split, b0, xi)):.8f} (b = 4/5), "
          f"{float(margin(s_split, b1, xi)):.6f} (b = 1)")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    main()

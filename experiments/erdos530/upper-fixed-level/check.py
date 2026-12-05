"""Exact checker for experiments/erdos530/upper-fixed-level/NOTES.md.

    python3 -I experiments/erdos530/upper-fixed-level/check.py

Standard library only.  Every comparison that the proof uses is made in exact rational
arithmetic (fractions.Fraction); floats appear only in the printed approximations.  Each
bound has the form  c0 + c1*m^(-a1) + c2*m^(-a2) + ...  with nonnegative c_i and positive
a_i, so its value at m = 2^256 bounds it for every m >= 2^256; the script evaluates that
endpoint value and checks the signs of the coefficients.  The labels (N1)...(N10) are those
of NOTES.md.
"""
from fractions import Fraction as Fr
import sys

checks = []


def check(label, ok, text):
    checks.append((label, bool(ok)))
    print("%-5s %s  %s" % (label, "ok  " if ok else "FAIL", text))


def sci(x):
    return "%.6e" % float(x)


# ---------------------------------------------------------------- constants
tau = Fr(1, 32)                 # Erdos530Gap103.tau
K = Fr(2999, 500)               # Erdos530Gap75.K
s = Fr(6997, 1000)              # Erdos530Gap75.sCoef
eps = Fr(1, 1250)               # Erdos530Gap75.eps
outer_rate = Fr(14012, 10**13)  # Erdos530Gap75.outerRate
grid_slack = Fr(2, 1000)        # GridLower / SeedLower: 32 + 2/1000
mass_loss = Fr(1, 10**5)        # SeedLower: mass >= 31 - 10^-5
A0 = 5                          # initial containers have at most 5 m points
P0 = 256
m0 = Fr(2**P0)                  # least m
r0 = Fr(2**(P0 // 2))           # sqrt(m0)
y0 = Fr(2**(P0 // 32))          # m0^(1/32)
LEVEL = 2**48                   # the fixed refinement level l
h = Fr(1000)                    # heavy threshold H = h sqrt(m)
beta = Fr(1, 3)                 # |B0| <= beta m

# kernel (1) of upper-smaller-k3: W(0) = T_{1/16}(0)/4 + sum c_h T_h(0)/100, T_h(0) = 1/h
W0 = Fr(16, 4) + sum(Fr(c, hh) for hh, c in enumerate((4, 2, 7, 10, 5, 37, 10), 1)) / 100
check("(N0)", W0 == Fr(2929, 700), "W(0) = %s = 2929/700 (kernel_zero)" % W0)


# ---------------------------------------------------------------- log 2, rationally
def log2_bracket(terms=40):
    """log 2 = 2 atanh(1/3) = 2 sum_{j>=0} (1/3)^(2j+1)/(2j+1); the tail after the term j = n
    is below 2 (1/3)^(2n+3) / ((2n+3)(1 - 1/9))."""
    lo = Fr(0)
    for j in range(terms + 1):
        lo += 2 * Fr(1, 3) ** (2 * j + 1) / (2 * j + 1)
    hi = lo + 2 * Fr(1, 3) ** (2 * terms + 3) / ((2 * terms + 3) * Fr(8, 9))
    return lo, hi


L_lo, L_hi = log2_bracket()
check("(L2)", Fr(6931471803, 10**10) < L_lo and L_hi < Fr(6931471808, 10**10),
      "0.6931471803 < log 2 < 0.6931471808 (the bounds of Real.log_two_gt_d9 / lt_d9)")


# ---------------------------------------------------------------- the reduction at level l
def record_fraction(level):
    """rho with rho * l = 18 (fixed_card_le_of_level)."""
    return Fr(18, level)


def leaf_rate_bound(level, j):
    """Upper bound for A0 * rho * (1 - log rho), rho = 18/2^j:
    log(1/rho) = j log 2 - log 18 <= j L_hi - 4 L_lo   (18 >= 16)."""
    rho = record_fraction(level)
    return A0 * rho * (1 + j * L_hi - 4 * L_lo)


def discard_bound(level, hh):
    """D <= c1 m^(3/2) + c2 m  for the estimate of Erdos530Gap103.discard with
    |adjacentPairs| <= 5 l m, 4 |edgeFreeQuadruples| <= 5 m (l^3 + 8 l^2),
    |S| <= m, |B| <= m/3 and H = hh sqrt(m)."""
    c1 = 2 * hh * A0 * level + 1 + 1
    c2 = Fr(13, 2) * A0 * level + 48 * Fr(A0, 4) * (level**3 + 8 * level**2) + Fr(2, 3)
    return c1, c2


def score_error(level, hh):
    """1024 W(0) (1/m + 2 D/m^2) at m = m0, an upper bound for every m >= m0."""
    c1, c2 = discard_bound(level, hh)
    d0 = c1 / r0 + c2 / m0
    return 1024 * W0 * (1 / m0 + 2 * d0), d0


# (N1) the pool
pool = (s + eps) * tau
check("(N1)", pool + 1 / m0 <= beta,
      "pool: (s+eps) tau + 1/m = %s + 2^-256 <= 1/3" % sci(pool))

# (N2) packing
check("(N2a)", h * h > 2 * beta, "h^2 = 10^6 > 2 beta = 2/3")
L_coef = beta * h / (h * h - 2 * beta)
theta = 2 * L_coef**2
check("(N2b)", theta == Fr(2 * 10**6, 2999998**2) and theta < Fr(1, 4000000),
      "theta = 2 (beta h/(h^2 - 2 beta))^2 = 2*10^6/2999998^2 = %s < 1/4000000" % sci(theta))
check("(N2c)", theta <= eps * tau and theta <= Fr(16, 9) / 18**4,
      "theta <= eps tau = %s and <= 16/9/18^4 = %s (hypothesis of outsider_samples)"
      % (sci(eps * tau), sci(Fr(16, 9) / 18**4)))
# pairs of listed maps: 2j translations, r reflections; C(2j,2) + C(r,2) + 2*(2j*r) <= 2 (j+r)^2
ok = all(2 * j * (2 * j - 1) // 2 + r * (r - 1) // 2 + 4 * j * r <= 2 * (j + r) ** 2
         for j in range(60) for r in range(60))
check("(N2d)", ok, "C(2j,2) + C(r,2) + 4jr <= 2(j+r)^2 for 0 <= j, r < 60 "
      "(identity: difference = j + r/2 + 3r^2/2 >= 0)")

# (N3) record
rho = record_fraction(LEVEL)
check("(N3)", LEVEL >= 3 and 0 < rho <= 1 and rho * LEVEL == 18,
      "l = 2^48 >= 3, rho = 18/2^48 in (0,1], rho l = 18; |F| <= 5 rho m = %s m" % sci(A0 * rho))

# (N4) the seed S'
check("(N4a)", A0 * rho <= 1 - tau, "|F| <= k:  5 rho <= 31/32")
check("(N4b)", 32 * (1 - tau - A0 * rho) >= 31 - mass_loss,
      "mass: 31 - 160 rho = 31 - %s >= 31 - 10^-5" % sci(160 * rho))
check("(N4c)", (1 - tau) * m0 + 1 <= m0, "|S'| <= k < (31/32) m + 1 <= m")

# (N5), (N6) census and discard
c1, c2 = discard_bound(LEVEL, h)
check("(N6a)", Fr(2, 3) <= 1 and Fr(1, 9) * Fr(4, 3) <= 1,
      "sqrt(2/3) <= 1 and (1/3) sqrt(4/3) <= 1 (squares compared)")
check("(N6b)", c1 > 0 and c2 > 0 and c1 + c2 / r0 <= 2**62,
      "D <= c1 m^(3/2) + c2 m <= 2^62 m^(3/2):  c1 = %s, c2 = %s, c1 + c2/2^128 = %s <= 2^62 = %s"
      % (sci(c1), sci(c2), sci(c1 + c2 / r0), sci(2**62)))

# (N7) the score error against the grid slack
err, d0 = score_error(LEVEL, h)
check("(N7)", err <= grid_slack,
      "D/m^2 <= %s;  1024 W(0) (1/m + 2D/m^2) <= %s <= 2/1000 (ratio %s)"
      % (sci(d0), sci(err), sci(grid_slack / err)))

# (N8) width
width_slack = (K + 1 - s - eps) * tau
check("(N8)", width_slack == Fr(1, 160000) and width_slack * m0 >= 1,
      "(K + 1 - s - eps) tau = 1/160000 and m/160000 >= 1;  "
      "(1 - tau) + (s + eps) tau = %s, 1 + K tau = %s" % (float(1 - tau + pool), float(1 + K * tau)))

# (N9) the count
leaf = leaf_rate_bound(LEVEL, 48)
check("(N9a)", 3240000 * 32 * 64 <= 296**3 * y0,
      "3240000*32*64 = %d <= 296^3 * 256 = %d  (fingerprintRate <= 296 y^-10, y = m^(1/32) >= 256)"
      % (3240000 * 32 * 64, 296**3 * 256))
cov = 2 * 296 * 64 / y0**9 + 64 / y0**31
check("(N9b)", cov < Fr(1, 10**17), "coverLog(M, tau)/m <= 37888/2^72 + 64/2^248 = %s < 10^-17" % sci(cov))
check("(N9c)", leaf < Fr(103, 10**13),
      "leaf rate 5 rho (1 + log(1/rho)) <= (90/2^48)(1 + 48 log2 - 4 log2) <= %s < 1.03e-11" % sci(leaf))
total = cov + leaf
check("(N9d)", total <= outer_rate,
      "total log count per m <= %s <= outerRate = %s (ratio %s)"
      % (sci(total), sci(outer_rate), sci(outer_rate / total)))

# (N10) hypothesis of the initial cover
check("(N10)", 10**14 / tau**2 <= m0, "10^14 / tau^2 = %s <= 2^256" % sci(10**14 / tau**2))

# ---------------------------------------------------------------- controls (not used by the proof)
print()
print("Controls at m = 2^256 (exact evaluations of the same bounds; not part of the proof):")
window = [j for j in range(8, 128)
          if cov + leaf_rate_bound(2**j, j) <= outer_rate and score_error(2**j, h)[0] <= grid_slack]
print("  levels l = 2^j for which the bounds (N7) and (N9d) both hold: j = %d .. %d" % (window[0], window[-1]))
check("(C1)", window == list(range(window[0], window[-1] + 1)) and 48 in window,
      "the passing levels form an interval containing j = 48")
# the level ceil(m^(1/8)) = 2^32 of the two-stage cover: a LOWER bound for its record rate,
# log(2^32/18) >= 32 log 2 - 5 log 2  (18 <= 32)
r8_lower = A0 * record_fraction(2**32) * (1 + 32 * L_lo - 5 * L_hi)
check("(C2)", r8_lower > outer_rate,
      "level 2^32 = m^(1/8): the record rate 5 rho (1 + log(1/rho)) is at least %s > outerRate, "
      "so that level cannot meet the count" % sci(r8_lower))
# the accepted heavy_list needs H = 18 m^(3/4) to get |Z| <= 16/9/18^4 m; the term 2 H |E| of
# the discard estimate at |E| = 5 l m is then 1024 W(0) * 2 * (2*18*5*l) / m^(1/4) at m = 2^256
old = 1024 * W0 * 2 * (2 * 18 * A0 * LEVEL) / Fr(2**64)
check("(C3)", old > grid_slack,
      "with H = 18 m^(3/4) the term 2H|E| of the estimate at l = 2^48 is %s > 2/1000: "
      "the estimate (N7) needs the sqrt-scale packing" % sci(old))

bad = [lab for lab, ok in checks if not ok]
print()
if bad:
    print("FAILED: " + ", ".join(bad))
    sys.exit(1)
print("ALL %d CHECKS PASSED" % len(checks))

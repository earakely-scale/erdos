"""Exact check of the numerals of `pair_tail_96` (brief T1 of ErdosSwarm/Erdos530Gap96/PLAN.md).

  python3 -IB tail96_check.py

Standard library, Fractions only (floats appear only in the printed values).

Statement (`PairTail96`, Erdos530Gap96/Data.lean). For m = sqrt(M) >= 2^512, an independence
number alpha with seed - f*m <= alpha <= (1 + 52 m^(-1/8)) m, and n < alpha + (25/2)*lam*m
whenever lam in [1/1000, sigma] and (1 - lam - f) m <= alpha, the product

  exp(coverLog M sigma + refineRate*m) * y^(-(seed - f m)) * (A^2/B)^alpha * (B/A)^n

is below 1/4, where sigma = 2/25, f = recFrac = 18*401/2^46, y = tilt = 101/100,
q = 1 - delta, delta = 163/2000, A = 1 - q + q y, B = (1 - q)^2 + (1 - (1 - q)^2) y and
seed = seedSize M sigma >= (1 - sigma) m.

Proof checked here (the Lean proof in ErdosSwarm/Erdos530Gap96/PairTail.lean follows it):

1. Cubic Taylor enclosures of log z on 1 <= z < 2 (`log_cubic_bounds` of
   Erdos530Gap78/Parameters.lean): with x = z - 1, t = x - x^2/2 + x^3/3, r = x^4/(1 - x),
   t - r <= log z <= t + r. log y is rounded down, log(A^2/B) and log(B/A) up, to multiples
   of 10^-11.
2. With u = m^(1/8) >= 2^64: 52 m^(-1/8) = 52/u <= 10^-6, so alpha <= (1 + 10^-6) m.
3. The exponent divided by m is at most the affine function
     g(x) = -(1 - sigma - f) ly + x la + nu lb,   x = alpha/m, nu = n/m,
   on x in [1 - sigma - f, 1 + 10^-6]. For x >= 1 - 1/1000 - f take lam = 1/1000; below,
   take lam = 1 - f - x in [1/1000, sigma]. So g is bounded by its values at the vertices
   x0 = 1 - sigma - f (nu = x0 + (25/2) sigma), x1 = 1 - 1/1000 - f and x2 = 1 + 10^-6
   (nu = x + 25/2000); each is checked to be <= -117/10^8. (The middle piece has slope
   la - (25/2 - 1) lb < 0, the top piece la + lb > 0, so x0 and x2 are the candidates.)
4. Counts. refineRate = rho*A0*(1 - log rho), rho = 18/2^46, A0 = 401, with log 18 >= 0 and
   log 2 < 0.6931471808 (Mathlib's Real.log_two_lt_d9): refineRate <= 34/10^10.
   coverLog M sigma = (2 p m + 1) log M with p = (3240000 log M/(sigma m))^(1/3). Since
   log M = 2 log m = 16 log u < 16 u and 3240000*16 u <= sigma u^2 for u >= 2^64, p <= u^-2,
   so coverLog <= (2 u^6 + 1)*16 u <= 48 u^7 = 48 m/u <= m/10^17. The normalized count
   coverLog/m <= 48/u decreases in m, so the check at 2^512 covers every m >= 2^512 (the
   table below evaluates the exact count in floats at several m to illustrate this).
5. Total: the log of the product is at most (-117/10^8 + 34/10^10 + 1/10^17) m < -log 4,
   since m >= 2^512 and log 4 < 3.
"""
from fractions import Fraction as F
from math import ceil, floor, log

TILT = F(101, 100)
DELTA = F(163, 2000)
SIGMA = F(2, 25)
SLOPE = F(25, 2)
LAM0 = F(1, 1000)
RHO = F(18, 2**46)
A0 = 401
FREC = RHO * A0
EPS = F(1, 10**6)
E = 10**11
LOG2_UP = F(6931471808, 10**10)


def enclosure(z):
    assert 1 <= z < 2
    x = z - 1
    t = x - x**2 / 2 + x**3 / 3
    r = x**4 / (1 - x)
    return t - r, t + r


assert FREC == F(3609, 2**45)
q = 1 - DELTA
A = 1 - q + q * TILT
B = (1 - q) ** 2 + (1 - (1 - q) ** 2) * TILT
n_tilt = floor(enclosure(TILT)[0] * E)
n_a = ceil(enclosure(A * A / B)[1] * E)
n_b = ceil(enclosure(B / A)[1] * E)
print("log tilt   >=", n_tilt, "/ 10^11   (float log:", f"{log(101 / 100):.12f})")
print("log(A^2/B) <=", n_a, "/ 10^11   (float log:", f"{log(float(A * A / B)):.12f})")
print("log(B/A)   <=", n_b, "/ 10^11   (float log:", f"{log(float(B / A)):.12f})")
assert (n_tilt, n_a, n_b) == (995032323, 840159137, 74148943)
ly, la, lb = F(n_tilt, E), F(n_a, E), F(n_b, E)
assert la > 0 and lb > 0

# step 2: 52/u <= 10^-6 for u >= 2^64
assert 52 * 10**6 <= 2**64

# step 3: the vertices of the affine bound
x0c = 1 - SIGMA - FREC
assert la - (SLOPE - 1) * lb < 0 < la + lb
vertices = {
    "x0 = 1 - sigma - f,   nu = x0 + (25/2)(1 - f - x0)": (x0c, x0c + SLOPE * (1 - FREC - x0c)),
    "x1 = 1 - 1/1000 - f,  nu = x1 + 25/2000          ": (1 - LAM0 - FREC, 1 - LAM0 - FREC + SLOPE * LAM0),
    "x2 = 1 + 10^-6,       nu = x2 + 25/2000          ": (1 + EPS, 1 + EPS + SLOPE * LAM0),
}
BOUND = -F(117, 10**8)
for name, (x, nu) in vertices.items():
    g = -x0c * ly + x * la + nu * lb
    print(f"{name}: g = {float(g):.6e}")
    assert g <= BOUND
assert SLOPE * (1 - FREC - x0c) == SLOPE * SIGMA  # lam = sigma at x0

# step 4: the counts
ref_up = RHO * A0 * (1 + 46 * LOG2_UP)
print(f"refineRate <= {float(ref_up):.6e}")
assert ref_up <= F(34, 10**10)
u0 = 2**64
assert 3240000 * 16 * u0 <= SIGMA * u0**2  # p <= u^-2 (and u^2 grows faster than u)
assert F(48, u0) <= F(1, 10**17)
total = BOUND + F(34, 10**10) + F(1, 10**17)
print(f"exponent / m <= {float(total):.6e}")
assert total < 0 and -total * 2**512 > 3  # beats log 4 < 3 at every m >= 2^512

# illustration (floats): the exact normalized cover count decreases in m
print("m = 2^k : coverLog/m (float), refineRate (float)")
ref_f = float(RHO) * A0 * (1 - log(float(RHO)))
for k in (512, 520, 600, 720, 1024):
    logm = k * log(2)
    logM = 2 * logm
    # p*m = (3240000 logM/sigma)^(1/3) m^(2/3); divide by m via logs to avoid overflow
    pm_over_m = (3240000 * logM / float(SIGMA)) ** (1 / 3) * 2 ** (-k / 3)
    cov = (2 * pm_over_m + 2.0 ** (-k)) * logM
    print(f"  2^{k}: {cov:.4e}, {ref_f:.6e}")
print("ALL CHECKS PASSED")

"""The rational numerals of ErdosSwarm/Erdos530Gap75/Parameters.lean (brief B4'), exactly.

  python3 -IB tail75_numerals.py

Cubic Taylor enclosure of log z on 1 <= z < 2 (`log_cubic_bounds`): with x = z - 1,
t = x - x^2/2 + x^3/3 and r = x^4/(1 - x), t - r <= log z <= t + r. The lower bound for the
tilt is rounded down and the two upper bounds are rounded up to multiples of 10^-11. The
script then evaluates the affine function of `affine_tail` at its three extreme points
(divided by m) and checks that each is at most -10^-9. Standard library, Fractions only.
"""
from fractions import Fraction as F
from math import ceil, floor

TILT = F(10003, 10000)
DELTA = F(3596, 100000)
K_TAU = F(2999, 500) / 32
LAM0 = F(4, 10**6)
E = 10**11


def enclosure(z):
    assert 1 <= z < 2
    x = z - 1
    t = x - x**2 / 2 + x**3 / 3
    r = x**4 / (1 - x)
    return t - r, t + r


q = 1 - DELTA
A = 1 - q + q * TILT
B = (1 - q) ** 2 + (1 - (1 - q) ** 2) * TILT
n_tilt = floor(enclosure(TILT)[0] * E)
n_a = ceil(enclosure(A * A / B)[1] * E)
n_b = ceil(enclosure(B / A)[1] * E)
print("log tilt >=", n_tilt, "/ 10^11")
print("log(A^2/B) <=", n_a, "/ 10^11")
print("log(B/A) <=", n_b, "/ 10^11")
assert (n_tilt, n_a, n_b) == (29995500, 27877319, 1039701)

ly, la, lb = F(n_tilt, E), F(n_a, E), F(n_b, E)
seed = F(31, 32) - F(1, 10**9)
lam_star = K_TAU / 96
assert lam_star == F(2999, 1536000) and LAM0 < lam_star < F(1, 100)
points = {
    "a = (1 + 1/1000) m, n = (1 + 96 lam0) m": (1 + F(1, 1000), 1 + 96 * LAM0),
    "a = (1 - lam0) m,   n = (1 + 96 lam0) m": (1 - LAM0, 1 + 96 * LAM0),
    "a = (1 - lam*) m,   n = (1 + K tau) m  ": (1 - lam_star, 1 + K_TAU),
}
for name, (a, n) in points.items():
    v = -seed * ly + a * la + n * lb
    print(f"{name}: {float(v):.6e}")
    assert v <= -F(1, 10**9)
# between lam0 and lam* the bound n < (1 + 96 lam) m at a = (1 - lam) m is increasing in lam
assert 96 * lb - la > 0
print("ALL CHECKS PASSED")

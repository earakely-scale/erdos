"""Exact verifier for the stored feasible point of the degree-four moment problem (NOTES.md §4).
Standard library only; every number is a fractions.Fraction.

A point is a triple (alpha, chi, upsilon) of complex numbers.  The stored measure is a finite sum of orbits:
  type "N": (r, e(u + i sg v), -2 e u) for e, sg in {+1, -1}, r = sqrt(3 - 5u^2 - v^2) > 0, weight/4 each;
  type "Z": (0, sqrt(3c), sqrt(3(1-c)) e^{-i sg theta}) for sg in {+1, -1}, cos(theta) = t, weight/2 each,
            with s = sqrt(c(1-c)) stored and checked.
A monomial alpha^a conj(alpha)^b chi^c conj(chi)^d ups^e conj(ups)^f is written (a, b, c, d, e, f).
On an "N" point its value is G * r^(a+b) with G in Q(i); the verifier keeps the even and the odd powers of r
apart and checks that the odd part of every orbit average is exactly 0, so the irrational r never enters.
On a "Z" orbit the average of e^{-i sg m theta} is the Chebyshev value T_|m|(t), a rational number.

usage: verify_moment_point.py [point.json]"""
import json, sys
from fractions import Fraction as Q
from pathlib import Path

T = Q(1, 3)
# (name, exponents, required value): the moments fixed by Lemma 1 and saturation
EQ = [
    ("1", (0, 0, 0, 0, 0, 0), Q(1)),
    ("|a|^2", (1, 1, 0, 0, 0, 0), Q(1)), ("|x|^2", (0, 0, 1, 1, 0, 0), Q(1)), ("|y|^2", (0, 0, 0, 0, 1, 1), Q(1)),
    ("|a|^4", (2, 2, 0, 0, 0, 0), 5 * T), ("|x|^4", (0, 0, 2, 2, 0, 0), 5 * T), ("|y|^4", (0, 0, 0, 0, 2, 2), 5 * T),
    ("|a|^2|x|^2", (1, 1, 1, 1, 0, 0), 2 * T), ("|a|^2|y|^2", (1, 1, 0, 0, 1, 1), 2 * T),
    ("|x|^2|y|^2", (0, 0, 1, 1, 1, 1), 2 * T),
    ("a^2 x*^2", (2, 0, 0, 2, 0, 0), -T),          # (iii): a + a' = x + x' only with a = a'
    ("a^2 x* y*", (2, 0, 0, 1, 0, 1), -T),         # (iv):  a + a' = x + y never
    ("|a|^2 x y*", (1, 1, 1, 0, 0, 1), -T),        # (ii):  a + x = a' + y only with a = a', x = y
    ("a x*", (1, 0, 0, 1, 0, 0), Q(0)),            # |A ∩ X| <= 1
    ("x y*", (0, 0, 1, 0, 0, 1), Q(0)),            # |X ∩ Y| <= 1
    ("a y*", (1, 0, 0, 0, 0, 1), Q(0)),            # |A ∩ Y| <= 1   (all three by (i))
]
# (name, exponents, lower bound): a count of solutions divided by k^2 (or k), minus the trivial character
LO = [
    ("a^2 y*^2", (2, 0, 0, 0, 0, 2), -T), ("x^2 y*^2", (0, 0, 2, 0, 0, 2), -T),
    ("a^2 a* x*", (2, 1, 0, 1, 0, 0), -T), ("a^2 a* y*", (2, 1, 0, 0, 0, 1), -T),
    ("x^2 a* x*", (0, 1, 2, 1, 0, 0), -T), ("x^2 a* y*", (0, 1, 2, 0, 0, 1), -T),
    ("x^2 x* y*", (0, 0, 2, 1, 0, 1), -T), ("y^2 a* x*", (0, 1, 0, 1, 2, 0), -T),
    ("y^2 a* y*", (0, 1, 0, 0, 2, 1), -T), ("y^2 x* y*", (0, 0, 0, 1, 2, 1), -T),
    ("a x x* y*", (1, 0, 1, 1, 0, 1), -T), ("a y x* y*", (1, 0, 0, 1, 1, 1), -T),
]
EQUALITIES = [(n, v) for n, _, v in EQ]
LOWER = [(n, v) for n, _, v in LO]
assert all(a + c + e == b + d + f for _, (a, b, c, d, e, f), _ in EQ + LO)        # balanced monomials only
assert len({m for _, m, _ in EQ + LO if sum(m) == 4}) == 21                        # all 6 + 15 of bidegree (2,2)

def cmul(p, q):
    return (p[0] * q[0] - p[1] * q[1], p[0] * q[1] + p[1] * q[0])
def cpow(p, n):
    out = (Q(1), Q(0))
    for _ in range(n):
        out = cmul(out, p)
    return out
def cheb(m, t):
    return [Q(1), t, 2 * t * t - 1][abs(m)]

def orbit_moments(o):
    """Exact orbit averages of all listed monomials, as a dict name -> Fraction."""
    out = {}
    if o["type"] == "N":
        u, v = Q(o["u"]), Q(o["v"])
        r2 = 3 - 5 * u * u - v * v                       # |alpha|^2 + |chi|^2 + |ups|^2 = 3 by construction
        assert r2 > 0
        for name, (a, b, c, d, e, f), _ in EQ + LO:
            even, odd = [Q(0), Q(0)], [Q(0), Q(0)]
            for sign in (1, -1):
                for sg in (1, -1):
                    chi, ups = (sign * u, sign * sg * v), (-2 * sign * u, Q(0))
                    assert 2 * chi[0] + ups[0] == 0 and ups[1] == 0      # 2 Re(chi conj(alpha)) + ups conj(alpha) = 0
                    g = cmul(cmul(cpow(chi, c), cpow((chi[0], -chi[1]), d)), cmul(cpow(ups, e), cpow(ups, f)))
                    g = (g[0] * r2 ** ((a + b) // 2), g[1] * r2 ** ((a + b) // 2))
                    acc = odd if (a + b) % 2 else even
                    acc[0] += g[0] / 4; acc[1] += g[1] / 4
            assert odd == [0, 0] and even[1] == 0, (name, o)
            out[name] = even[0]
    else:
        c, s, t = Q(o["c"]), Q(o["s"]), Q(o["t"])
        assert 0 <= c <= 1 and s >= 0 and s * s == c * (1 - c) and -1 <= t <= 1
        for name, (a, b, cc, d, e, f), _ in EQ + LO:
            if a + b > 0:
                out[name] = Q(0)                          # alpha = 0, so the second identity holds trivially
                continue
            if (cc + d) % 2 == 0:
                mod = (3 * c) ** ((cc + d) // 2) * (3 * (1 - c)) ** ((e + f) // 2)
            else:                                         # sqrt(3c) sqrt(3(1-c)) = 3 s
                mod = (3 * c) ** ((cc + d - 1) // 2) * (3 * (1 - c)) ** ((e + f - 1) // 2) * 3 * s
            out[name] = mod * cheb(e - f, t)              # average of e^{-i sg (e-f) theta} over sg = +-1
    return out

def main():
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("moment_point.json")
    orbits = json.loads(path.read_text())["orbits"]
    total = {n: Q(0) for n, _ in EQUALITIES + LOWER}
    zmass = Q(0)
    for o in orbits:
        w = Q(o["weight"])
        assert w > 0
        if o["type"] == "Z":
            zmass += w
        for n, val in orbit_moments(o).items():
            total[n] += w * val
    ok = True
    for n, v in EQUALITIES:
        good = total[n] == v
        ok &= good
        print("  E %-11s = %-6s %s" % (n, total[n], "ok" if good else "FAIL (required %s)" % v))
    for n, v in LOWER:
        good = total[n] >= v
        ok &= good
        print("  E %-11s = %-22s >= %-5s %s" % (n, total[n], v, "ok" if good else "FAIL"))
    print("orbits %d (N: %d, Z: %d); mass on {alpha = 0} = %s = %.6f" % (
        len(orbits), sum(o["type"] == "N" for o in orbits), sum(o["type"] == "Z" for o in orbits), zmass, zmass))
    print("moment point: all %d equalities and %d inequalities hold exactly" % (len(EQUALITIES), len(LOWER))
          if ok else "moment point: FAILED")
    sys.exit(0 if ok else 1)

if __name__ == "__main__":
    main()

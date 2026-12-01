"""Independent check of Theorem 1(b) certificates in a log: for u <= UMAX,
recompute v_p(Psi_u(k-1)) as v_p(Res(Phi_u(X), X^2-(k-1)X+1)) / 2
(the resultant equals Psi_u(k-1)^2), and recheck self-conjugacy of p mod w
and primality of p.  For u = 1 recheck v_p(k-3).
Usage: python3 spotcheck.py LOG [UMAX]"""
import re, sys
from sympy import symbols, cyclotomic_poly, resultant, isprime
from sympy.ntheory import n_order
X = symbols('X')
umax = int(sys.argv[2]) if len(sys.argv) > 2 else 200
def v(x, p):
    c = 0
    while x % p == 0:
        x //= p; c += 1
    return c
checked = 0
for line in open(sys.argv[1]):
    m = re.match(r"k=(\d+) n=(\d+)", line)
    if not m:
        continue
    k, n = int(m[1]), int(m[2])
    for g, w, u, p, vv in re.findall(r"g=(\d+):(?:T1\()?w=(\d+),u=(\d+),p=(\d+),v=(\d+)", line):
        g, w, u, p, vv = map(int, (g, w, u, p, vv))
        if u > umax:
            continue
        from math import gcd
        assert n % w == 0 and w // gcd(w, g) == u and isprime(p)
        o = n_order(p, w)
        assert o % 2 == 0 and pow(p, o // 2, w) == w - 1
        if u == 1:
            got = v(k - 3, p)
        else:
            r = int(resultant(cyclotomic_poly(u, X), X**2 - (k - 1) * X + 1, X))
            assert r > 0 and v(r, p) % 2 == 0
            got = v(r, p) // 2
        assert got == vv and got % 2 == 1, (k, g, w, u, p, vv, got)
        checked += 1
print("checked", checked, "certificates, all OK")

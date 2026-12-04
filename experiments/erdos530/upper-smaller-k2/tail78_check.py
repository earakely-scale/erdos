from decimal import Decimal as D, getcontext
getcontext().prec = 80
P = 360
ln2 = D(2).ln()
m = D(2) ** P
lnm = P * ln2
tau = D(1) / 32
delta = D(36925) / 10**6
q = 1 - delta
y = D(10003) / 10000
A = delta + q * y
B = delta**2 + (1 - delta**2) * y
LA, LB = (A * A / B).ln(), (B / A).ln()
f = 64 * m ** (D(-5) / 32)
d = 52 * m ** (D(-1) / 8)
lam0 = D(4) / 10**6
lams = 7 * tau / 96
Bm = (2 * (D(3240000) * 32) ** (D(1) / 3) * (2 * lnm) ** (D(4) / 3) * m ** (D(-1) / 3)
      + 2 * lnm / m + 32 * 5 * m ** (D(-1) / 8) * (1 + lnm / 8 - D(32).ln()))
Rm = 24 * m ** (D(-5) / 32) * (1 + D(5) / 16 * lnm)
counts = Bm + Rm
print("counts/m", counts)
verts = {"a=1+d,nu=1+96lam0": (1 + d, 1 + 96 * lam0),
         "a=1-lam0,nu=1+96lam0": (1 - lam0, 1 + 96 * lam0),
         "a=1-lam*,nu=1+7tau": (1 - lams, 1 + 7 * tau)}
worst = None
for k, (a, nu) in verts.items():
    E = -(1 - tau - f) * y.ln() + a * LA + nu * LB
    print(k, "main/m", E)
    worst = E if worst is None else max(worst, E)
tot = worst + counts
print("worst (main+counts)/m", tot, " times m:", tot * m)
assert tot < 0 and tot * m < -D(4).ln()
eta = D(1) / 10**9
assert (D(31) / 32) ** 2 < (1 - delta - eta) * (D(77) / 78) ** 2
print("(31/32)^2 < (1-delta-eta)(77/78)^2:", (1 - delta - eta) * (D(77) / 78) ** 2 - (D(31) / 32) ** 2)
print("ALL CHECKS PASSED")

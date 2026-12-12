"""Independent exact check of the constants in upper-cap/NOTES.md (t-6d0ca57990).

    python3 -B verify_cap.py

Written without reading or importing check.py. All comparisons that involve
sqrt(2) are decided exactly: a number p + q*sqrt(2) with rational p, q has the
sign of p when q = 0 and otherwise is compared through p^2 versus 2 q^2.
Other square roots enter through rational enclosures from math.isqrt.
The one exception is the Lemma 2 brute force at the end. It is a structural
test (fibres and matchings are exact), and only its weight sums use floats,
with a 1e-12 tolerance.
"""

import random
from fractions import Fraction as Fr
from itertools import combinations


def sign_p_q_sqrt2(p, q):
    """Exact sign of p + q*sqrt(2) for rationals p, q."""
    p, q = Fr(p), Fr(q)
    if q == 0:
        return (p > 0) - (p < 0)
    if p == 0:
        return (q > 0) - (q < 0)
    if (p > 0) == (q > 0):
        return 1 if p > 0 else -1
    # opposite signs: compare |p| with |q| sqrt 2
    d = p * p - 2 * q * q
    if d == 0:
        return 0
    big_p = d > 0
    return (1 if p > 0 else -1) if big_p else (1 if q > 0 else -1)


def F_parts(z):
    """F(z) = z^2 + 2z - 2 - C*(1-z)^2 with C = 3 + 2 sqrt 2, as p + q sqrt 2."""
    z = Fr(z)
    w = (1 - z) ** 2
    return z * z + 2 * z - 2 - 3 * w, -2 * w


def F_sign(z):
    return sign_p_q_sqrt2(*F_parts(z))


CHECKS = []


def check(name, ok, detail=""):
    CHECKS.append((name, bool(ok)))
    print(f"[{'ok' if ok else 'FAIL'}] {name}" + (f": {detail}" if detail else ""))


def dec(x, digits=12):
    x = Fr(x)
    s = "-" if x < 0 else ""
    x = abs(x)
    ip = x.numerator // x.denominator
    fp = (x - ip) * 10 ** digits
    return f"{s}{ip}.{fp.numerator // fp.denominator:0{digits}d}"


# ---------------------------------------------------------------- Theorem 1 cap
print("== Theorem 1: the cap k_* ==")
# F(z) = (1-C) z^2 + (2+2C) z - (2+C); F'(z) = 2(1-C) z + 2 + 2C is linear,
# F'(0) = 2 + 2C > 0 and F'(1) = 4 > 0, so F is strictly increasing on [0, 1].
def dF_parts(z):
    """F'(z) = 2(1-C)z + 2 + 2C = (8 - 4z) + (4 - 4z) sqrt 2."""
    z = Fr(z)
    return 8 - 4 * z, 4 - 4 * z


check("F'(0) = 8 + 4 sqrt2 > 0 and F'(1) = 4 > 0, F' linear, so F increasing on [0,1]",
      sign_p_q_sqrt2(*dF_parts(0)) > 0 and dF_parts(1) == (4, 0))
check("F(0) < 0 < F(1)", F_sign(0) < 0 < F_sign(1), "F(0) = -(2+C), F(1) = 1")
lo, hi = Fr(79884403, 10 ** 8), Fr(79884404, 10 ** 8)
check("0.79884403 < k_* < 0.79884404", F_sign(lo) < 0 < F_sign(hi))
# the closed form: discriminant of F is 4(C+3), root ((1+C) - sqrt(C+3))/(C-1),
# rationalised to (C+2)/(C+1+sqrt(C+3)).  Check symbolically on a float and on
# the exact bracket: evaluate the closed form with interval bounds of sqrt 2.
r2_lo, r2_hi = Fr(14142135623730950, 10 ** 16), Fr(14142135623730951, 10 ** 16)
assert r2_lo ** 2 < 2 < r2_hi ** 2


def isqrt_bounds(x, scale=10 ** 30):
    """Rational lo <= sqrt(x) <= hi for rational x >= 0."""
    from math import isqrt
    n = x * scale * scale
    a = isqrt(n.numerator // n.denominator)
    return Fr(a, scale), Fr(a + 1, scale)


def kstar_closed_bounds():
    C_lo, C_hi = 3 + 2 * r2_lo, 3 + 2 * r2_hi
    s_lo, _ = isqrt_bounds(C_lo + 3)
    _, s_hi = isqrt_bounds(C_hi + 3)
    return (C_lo + 2) / (C_hi + 1 + s_hi), (C_hi + 2) / (C_lo + 1 + s_lo)


k_lo, k_hi = kstar_closed_bounds()
check("closed form (C+2)/(C+1+sqrt(C+3)) lies in the same bracket",
      lo < k_lo and k_hi < hi, f"[{dec(k_lo, 14)}, {dec(k_hi, 14)}]")
check("F changes sign inside the closed-form enclosure",
      F_sign(k_lo - Fr(1, 10 ** 12)) < 0 < F_sign(k_hi + Fr(1, 10 ** 12)))
# floor sqrt(k_*) = 0.89378075...
f_lo, f_hi = Fr(89378075, 10 ** 8), Fr(89378076, 10 ** 8)
check("0.89378075 < sqrt(k_*) < 0.89378076", F_sign(f_lo ** 2) < 0 < F_sign(f_hi ** 2))
# A3: c^2 = kappa^2/q > max(k^2/q, q) >= k; min over q of max(k^2/q, q) is k at q = k.
grid_ok = all(max(k_lo ** 2 / q, q) >= k_lo for q in (Fr(i, 1000) for i in range(1, 1001)))
check("max(k^2/q, q) >= k on q = i/1000 (k = lower enclosure of k_*)", grid_ok)

# ------------------------------------------------- the example and the old cap
print("== Three-group example and the old cap ==")
x = Fr(81, 100)
check("x + (sqrt2-1)/3 < 1 at x = 81/100", sign_p_q_sqrt2(1 - x + Fr(1, 3), Fr(-1, 3)) > 0)
check("x^2 + 2x < 2 + 1/3 at x = 81/100", x * x + 2 * x < 2 + Fr(1, 3), dec(x * x + 2 * x, 4))
w = (1 - x) ** 2
check("C_*(1-x)^2 < 1/3 at x = 81/100 (so three groups of 1/3 violate (5))",
      sign_p_q_sqrt2(Fr(1, 3) - 3 * w, -2 * w) > 0)
check("k_* < 81/100 (F(0.81) > 0), so (1) excludes [0.81, old cap] at t >= 1", F_sign(x) > 0)
old = Fr(84272410, 10 ** 8)
h = Fr(5, 2) * (1 + Fr(1, 1024) - old)
check("old-cap budget h = (5/2)(1+1/1024-0.84272410) in (1/3, 1/2)",
      Fr(1, 3) < h < Fr(1, 2), dec(h, 8))

# Equal groups closed under inversion (the leading-order equality cases):
# j groups of mass t/j, product sum t^2/j.  With t = 1 the old count
# x^2 + 2x <= 2 + 1/j and the window bound x + (sqrt2-1)/j <= 1 allow some
# x > k_* for every j; (5) needs j*(1/j)^2 = 1/j <= C_*(1-x)^2.
print("== Equal inverse-closed groups at t = 1 ==")
for j in range(1, 9):
    hm = Fr(1, j)
    # largest x allowed by the old two constraints, found by bisection on rationals
    a, b = Fr(0), Fr(1)
    for _ in range(60):
        mid = (a + b) / 2
        ok_old = mid * mid + 2 * mid <= 2 + hm and sign_p_q_sqrt2(1 - mid + hm, -hm) >= 0
        a, b = (mid, b) if ok_old else (a, mid)
    # (5) at that x
    w = (1 - a) ** 2
    excl = sign_p_q_sqrt2(hm - 3 * w, -2 * w) > 0  # 1/j > C_*(1-x)^2
    if F_sign(a) > 0:
        check(f"j={j}: old constraints allow x up to {dec(a, 6)} > k_*; (5) excludes that x", excl)
    else:
        check(f"j={j}: old constraints already give x <= {dec(a, 6)} <= k_*", True)

# ---------------------------------------------------------------- loss identity
print("== Loss identity ==")
rng = random.Random(530)
ok = True
for _ in range(2000):
    # groups indexed 0..k-1 with an involution inv (closed under inversion)
    k = rng.randint(1, 8)
    perm = list(range(k))
    inv = list(range(k))
    idx = list(range(k))
    rng.shuffle(idx)
    while len(idx) >= 2 and rng.random() < 0.6:
        i, j2 = idx.pop(), idx.pop()
        inv[i], inv[j2] = j2, i
    hs = [Fr(rng.randint(0, 50), 100) for _ in perm]
    b_ = sum(hs) + Fr(rng.randint(0, 30), 100)
    hm = max(hs)
    lhs = b_ * hm - sum(hs[g] * hs[inv[g]] for g in perm)
    rhs = (hm * (b_ - sum(hs)) + sum(hs[g] * (hm - hs[g]) for g in perm)
           + Fr(1, 2) * sum((hs[g] - hs[inv[g]]) ** 2 for g in perm))
    ok &= lhs == rhs
check("b*h - sum h_g h_{g^-1} = h(b - sum h_g) + sum h_g(h-h_g) + 1/2 sum (h_g-h_{g^-1})^2 (2000 random cases)", ok)

# ------------------------------------------------------- the sqrt(j) inequality
print("== sqrt(j) <= (1+sqrt2)(sqrt(1+j)-1) ==")
# Equivalent after the identity sqrt j/(sqrt(1+j)-1) = sqrt(1+1/j) + 1/sqrt j.
# Exact check for j <= 2000: with u = sqrt(1+1/j), v = 1/sqrt j (both decrease in j,
# equal to sqrt 2 and 1 at j = 1), test u + v <= 1 + sqrt 2 via rational upper bounds.
ok = True
for j in range(1, 2001):
    _, u_hi = isqrt_bounds(1 + Fr(1, j))
    _, v_hi = isqrt_bounds(Fr(1, j))
    if j == 1:
        continue  # equality case: sqrt 2 + 1
    ok &= u_hi + v_hi <= 1 + r2_lo
check("u + v <= 1 + sqrt 2 for 2 <= j <= 2000 (equality at j = 1)", ok)

# ----------------------------------------------------------- the final limit (2)
print("== The bound (2) ==")
q = Fr(103, 150)
delta = 1 - q
kappa = Fr(7687, 10000)
r0 = Fr(18167, 20000)
s = Fr(2880000, 391819)
check("s = 2/(2721/10000 - 1/288000)", s == 2 / (Fr(2721, 10000) - Fr(1, 288000)))
Cp = Fr(5828428, 10 ** 6)
check("C_+ = 5.828428 >= C_* = 3 + 2 sqrt 2", sign_p_q_sqrt2(Cp - 3, -2) > 0)


def H(z, C=Cp):
    return (2 + C * (1 - z) ** 2 - z * z) / (2 * z)


check("H(z) = (2+C)/(2z) - C + (C-1)z/2 (identity at 50 rationals)",
      all(H(z) == (2 + Cp) / (2 * z) - Cp + (Cp - 1) * z / 2
          for z in (Fr(i, 50) for i in range(1, 51))))
check("kappa <= r0 <= 1", kappa <= r0 <= 1)
check("r0 > 1 - 1/s (four-fifths slope applies on [r0, 1])", r0 > 1 - 1 / s, dec(1 - 1 / s, 8))
check("delta * s > 1 (so z + delta s (1-z) is decreasing)", delta * s > 1, dec(delta * s, 6))
m1 = kappa - q * (kappa + delta * H(kappa))
m2 = kappa - q * (r0 + delta * H(r0))
m3 = kappa - q * (r0 + delta * s * (1 - r0))
for name, mm in (("x = kappa via (1)", m1), ("x = r0 via (1)", m2), ("x = r0 via slope", m3)):
    check(f"margin {name} > 1/50000", mm > Fr(1, 50000), dec(mm, 10))
# convexity of z + delta H(z): H'' = (2+C)/z^3 > 0; also scan a rational grid
grid = [kappa + (r0 - kappa) * Fr(i, 400) for i in range(401)]
mx = max(z + delta * H(z) for z in grid)
check("grid max of z + delta H(z) on [kappa, r0] is at an endpoint",
      mx == max(kappa + delta * H(kappa), r0 + delta * H(r0)))
# direct scan of the whole region x in [kappa, 1] with the better of the two bounds
worst = None
for i in range(2001):
    z = kappa + (1 - kappa) * Fr(i, 2000)
    tmax = H(z) if z <= r0 else s * (1 - z)
    if z >= 1 - 1 / s:
        tmax = min(tmax, s * (1 - z))
    mm = kappa - q * (z + delta * max(tmax, 0))
    worst = mm if worst is None or mm < worst else worst
check("min margin over 2001 grid points of [kappa, 1] > 1/50000", worst > Fr(1, 50000), dec(worst, 10))
# monotonicity in C: dH/dC = (1-z)^2/(2z) >= 0, so C_+ >= C_* only weakens the test
bound2 = kappa ** 2 * Fr(150, 103)
check("(7687/10000)^2 * 150/103 < 0.92765^2", bound2 < Fr(92765, 10 ** 5) ** 2,
      f"coefficient^2 = {dec(bound2, 10)}")
check("(7687/10000) sqrt(150/103) > 0.92764 (bound is sharp to 5 digits)",
      bound2 > Fr(92764, 10 ** 5) ** 2)
check("new limit below the previous 0.92949005", bound2 < Fr(92949005, 10 ** 8) ** 2)

# binomial mode: M = floor(N/q) gives N < (M+1) q < N + 1
ok = True
for N in range(1, 200001):
    M = (N * q.denominator) // q.numerator
    ok &= N < (M + 1) * q < N + 1 and M * q <= N
check("N < (M+1)q < N+1 and Mq <= N for M = floor(N/q), 1 <= N <= 200000", ok)

# ------------------------------------------------------- Lemma 2, brute force
print("== Lemma 2: surviving pairs at one distance form a matching between two fibres ==")


def lemma2_trial(rng):
    M = rng.randint(30, 70)
    S = sorted(rng.sample(range(1, M + 1), rng.randint(5, 9)))
    Sset = set(S)
    used = set(S)
    layers = [list(S)]
    maps = [(1, 0)]
    for _ in range(rng.randint(1, 3)):
        sg = rng.choice((1, -1))
        # p(z) = sg*z + c takes C into S: C = p^{-1}(subset of S)
        c = rng.randint(-M, 2 * M)
        pre = [(a - c) * sg for a in S if rng.random() < 0.7]
        Ci = [u for u in pre if 1 <= u <= M and u not in used]
        if not Ci:
            continue
        used |= set(Ci)
        layers.append(Ci)
        maps.append((sg, c))
    U = sorted(used)
    layer_of, label = {}, {}
    for i, Ci in enumerate(layers):
        sg, c = maps[i]
        for u in Ci:
            layer_of[u] = i
            label[u] = sg * u + c
            assert label[u] in Sset
    pairs = list(combinations(U, 2))
    edges = {p for p in pairs if rng.random() < 0.08 and not (p[0] in Sset and p[1] in Sset)}
    removed = set()
    removed |= {p for p in pairs if label[p[0]] == label[p[1]]}
    removed |= edges
    Uset = set(U)
    for a in U:  # progressions (a, a+d, a+2d)
        for b in U:
            if b > a and 2 * b - a in Uset:
                removed |= {(a, b), (b, 2 * b - a)}
    for quad in combinations(U, 4):
        a, b, c, d = quad
        for (p1, p2) in (((a, d), (b, c)), ((a, c), (b, d)), ((a, b), (c, d))):
            if sum(p1) == sum(p2):
                if not any(tuple(sorted(e)) in edges for e in combinations(quad, 2)):
                    removed |= set(combinations(quad, 2))

    def h_of(i, k):  # p_k^{-1} p_i as (sign, shift): z -> sg*z + sh
        si, ci = maps[i]
        sk, ck = maps[k]
        return (si * sk, sk * (ci - ck))

    bydist = {}
    for p in pairs:
        bydist.setdefault(p[1] - p[0], []).append(p)
    for d, ps in bydist.items():
        for P1, P2 in combinations(ps, 2):
            if len(set(P1) | set(P2)) < 4:
                continue
            cross = None
            for u in P1:
                for w in P2:
                    if tuple(sorted((u, w))) in edges:
                        cross = (u, w)
                        break
                if cross:
                    break
            if cross is None:
                continue  # an edge-free additive four-set, already removed
            u, w = cross
            v = P1[0] if P1[1] == u else P1[1]
            z = P2[0] if P2[1] == w else P2[1]
            # h with h(u) = w, h(v) = z
            hh = (1, w - u) if w - u == z - v else (-1, u + w)
            assert hh[0] * v + hh[1] == z
            i, j, k, l = layer_of[u], layer_of[v], layer_of[w], layer_of[z]
            if hh != h_of(j, l) or hh != h_of(i, k):
                removed |= {P1, P2}
    weight = {}
    from collections import Counter
    dcount = Counter(label.values())
    for u in U:
        weight[u] = 1 / dcount[label[u]] ** 0.5
    ok = True
    excess = 0.0
    for d, ps in bydist.items():
        surv = [p for p in ps if p not in removed]
        fibres = {frozenset((label[p[0]], label[p[1]])) for p in surv}
        ends = [x for p in surv for x in p]
        ok &= len(fibres) <= 1 and len(ends) == len(set(ends))
        rw = sum(weight[p[0]] * weight[p[1]] for p in ps)
        excess += max(rw - 1, 0)
        if surv:
            ok &= sum(weight[p[0]] * weight[p[1]] for p in surv) <= 1 + 1e-12
    ok &= excess <= len(removed) + 1e-9
    return ok, len(layers)


rng = random.Random(9295)
res = [lemma2_trial(rng) for _ in range(300)]
check("300 random layered configurations: matching between two fibres, weight <= 1, "
      "excess <= removed pairs", all(r[0] for r in res),
      f"layers used: {sorted(set(r[1] for r in res))}")

print()
bad = [n for n, ok in CHECKS if not ok]
print(f"{len(CHECKS)} checks, {len(bad)} failed")
if bad:
    raise SystemExit(1)

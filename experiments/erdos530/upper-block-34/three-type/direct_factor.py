#!/usr/bin/env python3
"""Exact checks for DIRECT_FACTOR.md (standard library only, deterministic).

1. Explicit characters of every abelian group of order 3k^2, k <= 10: for each
   nonempty prime set P and each choice of cyclic direct factors, the orders of
   the characters nontrivial on every chosen order-p element equal the set
   M = {n | exp G : p^e_p | n for p in P}; kernels have size N/n; the largest
   Lemma 1 threshold over M is N 2^(|P|-1) / prod p^e_p; nonempty subset sums
   of the chosen elements are nonzero; the finite-difference operator kills
   every sum of functions each invariant under one chosen element, and its
   value at zero equals the signed subset expansion.
2. Lemma 1 on all Sidon sets containing zero in ten small noncyclic groups:
   exact vanishing by division by the cyclotomic polynomial, compared with the
   Ramanujan-sum identity and with inequality (2).
3. Coverage table for k = 2..30 over all abelian groups of order 3k^2, the
   k = 25 listing, and the prime-power corollary for p^a <= 10^6. Besides (5)
   and the accepted enumerations (k <= 5), the table applies the accepted
   prime-size theorem (PRIME_TILINGS.md: no group of order 3p^2) and the
   G[2] test |G[2]| <= k of section 5, in that order.
4. The G[2] lemma on every tiling (T) with k = 2 in Z_12 and C_2 x C_6:
   G[2] lies in Y - A, and when Y is Sidon each coset a + G[2] holds at
   most one point of Y.

Run from the repository root:
    python3 -ISB experiments/erdos530/upper-block-34/three-type/direct_factor.py
"""
from itertools import combinations, product
from math import gcd
import random

# ---------------------------------------------------------------- arithmetic

def factor(n):
    out, p = {}, 2
    while p * p <= n:
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out

def lcm(a, b):
    return a // gcd(a, b) * b

def phi(n):
    r = n
    for p in factor(n):
        r = r // p * (p - 1)
    return r

def mobius(n):
    f = factor(n)
    if any(e > 1 for e in f.values()):
        return 0
    return -1 if len(f) % 2 else 1

def omega(n):
    return len(factor(n))

def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]

def partitions(v, mx=None):
    if mx is None:
        mx = v
    if v == 0:
        yield ()
        return
    for first in range(min(v, mx), 0, -1):
        for rest in partitions(v - first, first):
            yield (first,) + rest

def groups_of_order(N):
    """All abelian groups of order N as lists of primary factors (p, e)."""
    f = sorted(factor(N).items())
    per_prime = [[tuple((p, e) for e in part) for part in partitions(v)]
                 for p, v in f]
    for choice in product(*per_prime):
        yield [pe for block in choice for pe in block]

def invariant_factors(G):
    """Invariant factors d_1 | d_2 | ... of a group given by primary factors."""
    by_p = {}
    for p, e in G:
        by_p.setdefault(p, []).append(e)
    length = max(len(v) for v in by_p.values())
    inv = [1] * length
    for p, es in by_p.items():
        es = sorted(es, reverse=True)
        for i, e in enumerate(es):
            inv[length - 1 - i] *= p ** e
    return inv

def exponent(G):
    r = 1
    for p, e in G:
        r = lcm(r, p ** e)
    return r

# ---------------------------------------------------------- cyclotomic test

_cyc = {}

def poly_divmod(num, den):
    """Integer polynomials, coefficient lists low -> high, den monic."""
    num = list(num)
    dq = len(den) - 1
    if len(num) - 1 < dq:
        return [0], num
    q = [0] * (len(num) - dq)
    for i in range(len(num) - 1, dq - 1, -1):
        c = num[i]
        if c:
            q[i - dq] = c
            for j, d in enumerate(den):
                num[i - dq + j] -= c * d
    return q, num[:dq] if dq else [0]

def cyclotomic(n):
    if n not in _cyc:
        poly = [-1] + [0] * (n - 1) + [1]
        for d in divisors(n):
            if d < n:
                poly, r = poly_divmod(poly, cyclotomic(d))
                assert not any(r)
        _cyc[n] = poly
    return _cyc[n]

def ramanujan(n, t):
    m = n // gcd(n, t % n)
    return mobius(m) * phi(n) // phi(m)

# --------------------------------------------------- explicit group helpers

class Group:
    def __init__(self, G):
        self.G = list(G)
        self.mods = [p ** e for p, e in self.G]
        self.N = 1
        for m in self.mods:
            self.N *= m
        self.L = exponent(self.G)
        self.w = [self.L // m for m in self.mods]
        self.elems = list(product(*[range(m) for m in self.mods]))

    def add(self, g, h):
        return tuple((a + b) % m for a, b, m in zip(g, h, self.mods))

    def sub(self, g, h):
        return tuple((a - b) % m for a, b, m in zip(g, h, self.mods))

    def t(self, c, g):
        """chi_c(g) = zeta_L^t(c, g)."""
        return sum(ci * gi * wi for ci, gi, wi in zip(c, g, self.w)) % self.L

    def order(self, c):
        return self.L // gcd(self.L, *[ci * wi for ci, wi in zip(c, self.w)])

def name(G):
    return " x ".join("C%d" % (p ** e) for p, e in G)

# ------------------------------------------------------------------ part 1

def part1(log):
    log.append("== Part 1: explicit characters in all abelian groups of order 3k^2, k<=10 ==")
    tot_groups = tot_cases = tot_chars = 0
    rng = random.Random(530)
    for k in range(2, 11):
        N = 3 * k * k
        for G in groups_of_order(N):
            Gr = Group(G)
            tot_groups += 1
            orders = {c: Gr.order(c) for c in Gr.elems}
            for c, n in orders.items():
                ker = sum(1 for g in Gr.elems if Gr.t(c, g) == 0)
                assert ker * n == N, (G, c)
            tot_chars += len(orders)
            primes = sorted({p for p, _ in G})
            for r in range(1, len(primes) + 1):
                for P in combinations(primes, r):
                    idx_choices = [[i for i, (q, _) in enumerate(G) if q == p]
                                   for p in P]
                    for idx in product(*idx_choices):
                        tot_cases += 1
                        s = []
                        for i in idx:
                            p, e = G[i]
                            v = [0] * len(G)
                            v[i] = p ** (e - 1)
                            s.append(tuple(v))
                        need = 1
                        for i in idx:
                            need *= G[i][0] ** G[i][1]
                        M = {n for n in divisors(Gr.L) if n % need == 0}
                        surv = {orders[c] for c in Gr.elems
                                if all(Gr.t(c, x) != 0 for x in s)}
                        assert surv == M, (G, P, idx, surv, M)
                        thr = max(_frac(N * 2 ** (omega(n) - 1), n)
                                  for n in M)
                        assert thr == _frac(N * 2 ** (r - 1), need)
                        zero = tuple([0] * len(G))
                        for rr in range(1, r + 1):
                            for T in combinations(s, rr):
                                acc = zero
                                for x in T:
                                    acc = Gr.add(acc, x)
                                assert acc != zero
                        check_operator(Gr, s, rng)
    log.append("groups %d, (P, factor) choices %d, characters %d: survivor orders = M,"
               " kernels N/n, max threshold N*2^(|P|-1)/prod p^e_p, subset sums nonzero,"
               " operator identities: all OK" % (tot_groups, tot_cases, tot_chars))

def _frac(a, b):
    g = gcd(a, b)
    return (a // g, b // g)

def check_operator(Gr, s, rng):
    """D = prod (1 - tau_x); f = sum f_x with f_x invariant under x."""
    index = {g: i for i, g in enumerate(Gr.elems)}
    f = [0] * Gr.N
    for x in s:
        # a random function constant on cosets of <x>
        val = {}
        for g in Gr.elems:
            orbit = [g]
            h = Gr.add(g, x)
            while h != g:
                orbit.append(h)
                h = Gr.add(h, x)
            key = min(orbit)
            if key not in val:
                val[key] = rng.randrange(-5, 6)
            f[index[g]] += val[key]
    h = list(f)
    for x in s:
        h = [h[index[g]] - h[index[Gr.add(g, x)]] for g in Gr.elems]
    assert all(v == 0 for v in h)
    # signed subset expansion of D at zero, for an arbitrary integer function
    F = [rng.randrange(-9, 10) for _ in range(Gr.N)]
    h = list(F)
    for x in s:
        h = [h[index[g]] - h[index[Gr.add(g, x)]] for g in Gr.elems]
    zero = tuple([0] * len(Gr.mods))
    total = 0
    for rr in range(len(s) + 1):
        for T in combinations(s, rr):
            acc = zero
            for x in T:
                acc = Gr.add(acc, x)
            total += (-1) ** rr * F[index[acc]]
    assert total == h[index[zero]]

# ------------------------------------------------------------------ part 2

def sidon_sets(Gr, kmax):
    """All Sidon sets containing zero (ordered differences distinct)."""
    zero = tuple([0] * len(Gr.mods))
    elems = Gr.elems[1:]
    out = []

    def rec(S, diffs, start):
        out.append(list(S))
        if len(S) == kmax:
            return
        for i in range(start, len(elems)):
            g = elems[i]
            new = []
            ok = True
            for a in S:
                for d in (Gr.sub(g, a), Gr.sub(a, g)):
                    if d in diffs or d in new:
                        ok = False
                        break
                    new.append(d)
                if not ok:
                    break
            if ok:
                rec(S + [g], diffs | set(new), i + 1)

    rec([zero], set(), 0)
    return out

def part2(log):
    log.append("== Part 2: Lemma 1 in noncyclic groups, exact ==")
    groups = [[(2, 1), (2, 1), (2, 1)], [(2, 1), (2, 2)], [(3, 1), (3, 1)],
              [(2, 1), (2, 1), (3, 1)], [(2, 2), (2, 2)], [(2, 1), (2, 3)],
              [(2, 1), (2, 1), (2, 2)], [(5, 1), (5, 1)], [(3, 1), (3, 2)],
              [(3, 1), (3, 1), (3, 1)]]
    for G in groups:
        Gr = Group(G)
        sets = sidon_sets(Gr, 8)
        chars = [(c, Gr.order(c)) for c in Gr.elems if Gr.order(c) > 1]
        zeros = boundary = tested = 0
        maxk = max(len(A) for A in sets)
        for A in sets:
            k = len(A)
            if k < 2:
                continue
            for c, n in chars:
                tested += 1
                D = Gr.N // n
                step = Gr.L // n
                ts = [Gr.t(c, a) // step for a in A]
                poly = [0] * n
                for x in ts:
                    poly[x] += 1
                _, r = poly_divmod(poly, cyclotomic(n))
                vanish = not any(r)
                # Ramanujan identity: sum_u |A^(chi^u)|^2 = sum_{a,b} c_n(t(a-b))
                S = sum(ramanujan(n, x - y) for x in ts for y in ts)
                assert (S == 0) == vanish, (G, A, c)
                assert S >= phi(n) * (k - D * 2 ** (omega(n) - 1))
                if vanish:
                    zeros += 1
                    assert k <= D * 2 ** (omega(n) - 1), (G, A, c)
                    if k == D * 2 ** (omega(n) - 1):
                        boundary += 1
        log.append("%-16s Sidon sets with 0: %6d (max size %d), (A, chi) pairs %8d,"
                   " zeros %6d, at equality k = D 2^(w-1): %5d"
                   % (name(G), len(sets), maxk, tested, zeros, boundary))

# ------------------------------------------------------------------ part 3

def criterion(G, k):
    """Return the prime sets P (largest cyclic factor at each p) that apply."""
    N = 3 * k * k
    E = {}
    for p, e in G:
        E[p] = max(E.get(p, 0), e)
    primes = sorted(E)
    good = []
    for r in range(1, len(primes) + 1):
        for P in combinations(primes, r):
            n0 = 1
            for p in P:
                n0 *= p ** E[p]
            if k > 3 * 2 ** (r - 1) and n0 > 3 * k * 2 ** (r - 1):
                good.append(P)
    return good

def is_cyclic(G):
    return len({p for p, _ in G}) == len(G)

def is_prime(n):
    return n > 1 and all(n % d for d in range(2, int(n ** 0.5) + 1))

def two_rank(G):
    """log_2 |G[2]|: the number of cyclic 2-power factors."""
    return sum(1 for p, _ in G if p == 2)

CLASSES = ["cyclic", "criterion", "enumeration", "prime", "two_torsion", "open"]

def status(G, k):
    """First class that excludes G (CLASSES order), with the sets P of (5)."""
    good = criterion(G, k)
    if is_cyclic(G):
        return "cyclic", good
    if good:
        return "criterion", good
    if k <= 5:
        return "enumeration", good
    if is_prime(k):
        return "prime", good          # PRIME_TILINGS.md: every group of order 3p^2
    if 2 ** two_rank(G) > k:
        return "two_torsion", good    # section 5: |G[2]| <= k
    return "open", good

def part3(log):
    log.append("== Part 3: abelian groups of order 3k^2, k = 2..30 ==")
    log.append("k   groups cyclic criterion(noncyclic) enumeration prime-size G[2] open"
               " | open groups (invariant factors)")
    total = {c: 0 for c in CLASSES}
    extra = []
    for k in range(2, 31):
        N = 3 * k * k
        rows = list(groups_of_order(N))
        cnt = {c: 0 for c in CLASSES}
        opens = []
        for G in rows:
            st, good = status(G, k)
            cnt[st] += 1
            total[st] += 1
            if st == "open":
                opens.append(",".join(map(str, invariant_factors(G))))
            if st in ("prime", "two_torsion"):
                extra.append("  k=%-2d %-11s %s" % (
                    k, st, ",".join(map(str, invariant_factors(G)))))
            # the G[2] test never contradicts an earlier class: where it applies
            # to a group already excluded, that group is one of the k <= 5 ones
            if 2 ** two_rank(G) > k and st not in ("two_torsion", "open"):
                assert st == "enumeration", (k, G, st)
        log.append("%-3d %6d %6d %9d %11d %10d %4d %4d | %s" % (
            k, len(rows), cnt["cyclic"], cnt["criterion"], cnt["enumeration"],
            cnt["prime"], cnt["two_torsion"], cnt["open"], "; ".join(opens)))
    log.append("totals over 2<=k<=30: %d groups; %s" % (
        sum(total.values()), ", ".join("%s %d" % (c, total[c]) for c in CLASSES)))
    log.append("excluded by the prime-size theorem or the G[2] test (invariant factors):")
    log.extend(extra)
    # cyclic groups: the criterion itself reproduces the cyclic theorem for k >= 4
    miss = [k for k in range(2, 400)
            if not criterion([(p, e) for p, e in factor(3 * k * k).items()], k)]
    log.append("cyclic Z_(3k^2), 2<=k<400, where the criterion (with P from the primes"
               " of N) does not apply: %s" % miss)
    log.append("== k = 25 (N = 1875) ==")
    for G in groups_of_order(3 * 25 * 25):
        st, good = status(G, 25)
        Gr_exp = exponent(G)
        log.append("  %-26s exponent %5d  %-10s applicable P: %s" % (
            name(G), Gr_exp, st, good if good else "-"))
    # prime-power corollary: k = p^a, p >= 5: applies iff e > a
    cases = 0
    for p in [q for q in range(5, 1001) if all(q % d for d in range(2, int(q ** 0.5) + 1))]:
        a = 1
        while p ** a <= 10 ** 6:
            for e in range(1, 2 * a + 1):
                G = [(3, 1), (p, e)]
                ok = bool(criterion(G, p ** a))
                assert ok == (e > a), (p, a, e)
                cases += 1
            a += 1
    log.append("prime-power corollary k=p^a, 5<=p<=997, p^a<=10^6, exponent p^e, 1<=e<=2a:"
               " criterion applies iff e > a in all %d cases" % cases)
    for p, label in [(2, "a>=2 and e>=a+2"), (3, "a>=2 and e>=a+2")]:
        bad = []
        for a in range(1, 16):
            for e in range(1, 2 * a + 1 + (p == 3)):
                G = [(p, e)] if p == 3 else [(3, 1), (2, e)]
                ok = bool(criterion(G, p ** a))
                if ok != (a >= 2 and e >= a + 2):
                    bad.append((a, e))
        assert not bad, (p, bad)
        log.append("k=%d^a, a<=15: criterion applies iff %s" % (p, label))

# ------------------------------------------------------------------ part 4

def part4(log):
    log.append("== Part 4: the G[2] lemma on all tilings (T) with k = 2 ==")
    for G in [[(3, 1), (2, 2)], [(2, 1), (2, 1), (3, 1)]]:
        Gr = Group(G)
        zero = tuple([0] * len(Gr.mods))
        H = [g for g in Gr.elems if Gr.add(g, g) == zero]
        pairs = list(combinations(Gr.elems, 2))
        tilings = with_sidon_Y = 0
        for a1 in Gr.elems[1:]:
            A = (zero, a1)
            for X in pairs:
                AX = [Gr.sub(a, x) for a in A for x in X]
                XA = [Gr.sub(x, a) for a in A for x in X]
                if len(set(AX + XA)) < 8:
                    continue
                for Y in pairs:
                    YA = [Gr.sub(y, a) for a in A for y in Y]
                    if len(set(AX + XA + YA)) != Gr.N:
                        continue
                    tilings += 1
                    # first half: (T) alone puts all of G[2] into Y - A
                    assert all(h in YA for h in H), (G, A, X, Y)
                    if Gr.add(Gr.sub(Y[0], Y[1]), Gr.sub(Y[0], Y[1])) != zero:
                        with_sidon_Y += 1
                        # second half: one point of Y per coset a + G[2]
                        for a in A:
                            assert sum(Gr.sub(y, a) in H for y in Y) <= 1
                        assert len(H) <= 2, (G, A, X, Y)
        log.append("%-16s |G[2]| = %d: tilings (T) with 0 in A %4d, all with G[2] in Y-A;"
                   " with Y Sidon %4d" % (name(G), len(H), tilings, with_sidon_Y))

def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled (no -O)")
    log = []
    part1(log)
    part2(log)
    part3(log)
    part4(log)
    print("\n".join(log))

if __name__ == "__main__":
    main()

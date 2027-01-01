"""Exact finite checks for the two obstructions in NOTES.md. Run with python3 -ISB."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import isqrt
from pathlib import Path
from runpy import run_path

prior = run_path(str(Path(__file__).resolve().parents[1] / "lower-middle-energy" / "check.py"))
is_prime, is_sidon, ruzsa = (prior[key] for key in ("is_prime", "is_sidon", "ruzsa"))


def mask(t, pairs):
    """The theorem takes pairs=t. The smaller test uses a single pair."""
    def offset(i):
        total = 0
        for _ in range(pairs):
            i, a = divmod(i, t)
            i, b = divmod(i, t)
            total += a * b
        assert not i
        return total % t
    k = t ** (2 * pairs)
    return [i + k * offset(i) for i in range(k)]


def character_checks():
    # Orthogonality checked in exponents: each off-diagonal inner product
    # consists of one complete set of t-th roots, in some order.
    for t in (2, 3, 5, 7, 11):
        assert is_prime(t)
        for h in range(1, t):
            for a, c in product(range(t), repeat=2):
                row = sorted(h * (a - c) * b % t for b in range(t))
                assert row == ([0] * t if a == c else list(range(t)))
        k = t ** (2 * t)
        # Squared normalized matrix bound per digit pair, then fourth power.
        assert Q(t * t * t, t**4) ** (2 * t) == Q(1, k)
    for t in (2, 3):
        R = mask(t, t)
        k = len(R)
        H = t * k
        assert sorted(a % k for a in R) == list(range(k))
        cyclic = Counter((x - y) % H for x in R for y in R)
        assert sum(v*v for v in cyclic.values()) <= k**3 * (Q(1, t) + Q(1, isqrt(k)))
    print("Character matrix orthogonality for t=2,3,5,7,11 and cyclic energies for t=2,3")


def example(pairs, q):
    t = 2
    R = mask(t, pairs)
    k = len(R)
    H = t * k
    n = q * (q - 1)
    assert is_prime(q) and q % H == 1 + k
    L, rem = divmod(n, k)
    assert rem == 0 and L % t != 0
    if pairs == t:
        assert q > k*k and all(not is_prime(x) for x in range(k*k + k + 1, q, H))
    m = t * n
    points = [a + H*j for j in range(L) for a in R]
    preimage = {x % n: x for x in points}
    assert len(points) == len(preimage) == n and 0 <= min(points) <= max(points) < m
    template, period = ruzsa(q)
    witness = [preimage[x] for x in template]
    assert period == n and len(witness) == q-1 and is_sidon(template, n) and is_sidon(witness)
    # Signed residues plus the triangular multiplicities of offset differences.
    counts = [0] * (2*m-1)
    for d, r in Counter(a-b for a in R for b in R).items():
        for j in range(1-L, L):
            counts[m-1+d+j*H] += r*(L-abs(j))
    assert counts[m-1] == n and counts == counts[::-1] and sum(counts) == n*n
    E = sum(c*c for c in counts)
    assert Q(n**3, 2*t) <= E <= n**3 * (Q(1,t) + Q(1, isqrt(k)))
    for K in (1, 2, 5):
        light = sum(c for c in counts[m:] if c*c <= K*K*n)
        assert light**2 <= (m*K)**2*n
    # Integer upper bound from (s-sqrt(n))^2 <= k*s for s >= sqrt(n).
    def allowed(s):
        return max(0, s*s+n-k*s)**2 <= 4*s*s*n
    upper = isqrt(n)+1
    while allowed(upper):
        upper += 1
    upper -= 1
    assert upper >= q-1
    if pairs != t:
        assert E == prior["additive_energy"](points)
        best = next(s for s in range(upper, 0, -1)
                    if any(is_sidon(C) for C in combinations(points, s)))
        assert best >= q-1
        print(f"One digit pair control: N={n}, q={q}, exact maximum={best}")
    else:
        print(f"Construction (1): t={t}, k={k}, q={q}, L={L}, N={n}, E={E}")
        print(f"Verified {q-1} <= s(A) <= {upper}, all residues used, all witness sums distinct")


def layers(S, v, p):
    # Scalar-valued labels. p=0 means integer labels.
    def project(x, y):
        return (y-x*v) % p if p else y-x*v
    fibres = Counter(project(x,y) for x,y in S)
    h, r = max(fibres.values()), len(fibres)
    sums = {(x+a, (y+b) % p if p else y+b) for x,y in S for a,b in S}
    out = Counter(project(x,y) for x,y in sums)
    assert len(sums) >= r*h
    for j in range(1, h+1):
        n = sum(c >= j for c in fibres.values())
        assert sum(c >= 2*j-1 for c in out.values()) >= min(2*n-1, p or 2*n-1)
    if not p or 2*r-1 <= p:
        assert len(sums) >= 4*len(S)-2*h-2*r+1


def line_checks():
    count = 0
    for code in product(range(-1, 3), repeat=5):
        S = [(x,y) for x,y in enumerate(code) if y >= 0]
        if not S:
            continue
        for p in (0, 3, 5):
            for v in range(p or 4):
                layers(S, v, p)
                count += 1
    print(f"Layer counts and (5) on {count} graphs with direction and target specified")


def add(d, e, sign=1):
    return d[0]+sign*e[0], d[1]+sign*e[1]


def score_check(F, M):
    # A scalar label stands for a row and offset, encoded without carries.
    cp = {add(d,e) for d in F for e in F}
    cm = {add(d,e,-1) for d in F for e in F}
    assert all(len({x for x,y in C}) == len(C) for C in (cp,cm))
    def scores(U):
        hits = Counter(add(s,z,-1) for s in cp for z in U)
        hits.update(add(s,z) for s in cm for z in U)
        w = {d: Q(c,2*len(U)) for d,c in hits.items() if 0 <= d[0] < M}
        mass = Counter()
        for d,c in w.items():
            mass[d[0]] += c
        assert max(mass.values()) <= 1
        return w
    delta = Q(1,10)
    f = scores(F)
    U = {d for d,c in f.items() if c > 1-delta**2}
    assert F <= U
    u = scores(U)
    assert sum(1-u[d] for d in F) == sum(1-f[d] for d in U) <= delta**2*len(F)
    D = {d for d in U if u.get(d,0) > 1-delta}
    # Check the pointwise inequalities behind (9) with smaller integral powers.
    weight = {d: c**9 * u.get(d,0)**4 for d,c in f.items()}
    assert sum(weight[d] for d in F) >= (1-4*delta**2)*len(F)
    assert sum(weight.values()) <= len(D)+M*((1-delta**2)**8+(1-delta)**3)
    bad = [(d,e) for d,e in product(sorted(D),repeat=2) if add(d,e) not in cp]
    assert len(bad) <= 2*delta*M*M
    left, right, sums = set(), set(), set()
    xy, yz, xz = set(), set(), set()
    for d,e in bad:
        s = add(d,e)
        if d in left or e in right or s in sums:
            continue
        left.add(d)
        right.add(e)
        sums.add(s)
        for y in U:
            x, z = add(d,y,-1), add(e,y)
            if x in cm and z in cp:
                assert (x,y) not in xy and (y,z) not in yz and (x,z) not in xz
                xy.add((x,y))
                yz.add((y,z))
                xz.add((x,z))
    triangles = sum((x,y) in xy and (y,z) in yz for x,z in xz for y in U)
    assert (1-4*delta)*len(U)*len(sums) <= len(xz) <= triangles <= len(U)*len(bad)
    S = {a for a in D-left-right if all(2*a[0] != b[0] for b in sums)}
    assert len(D)-len(S) <= 3*len(sums)
    assert {add(d,e) for d,e in product(S,repeat=2)} <= cp | sums
    for d,e,a in product(S,repeat=3):
        if d[0]+e[0] == 2*a[0]:
            assert d[1]+e[1] == 2*a[1]
    return len(U-F), len(bad), len(xz)


def transfer_checks():
    totals = Counter()
    for sites in prior["all_subsets"](range(9)):
        if not sites:
            continue
        for b in (0, 4):
            F = {(a, a+b*(a//6)) for a in sites}
            # The bent map is used only where it preserves all sums.
            if len({add(x,y) for x in F for y in F}) != len({x+y for x in sites for y in sites}):
                continue
            totals[score_check(F,9)] += 1
    extra = score_check({(a,2*a) for a in (0,1,3,7,8,10)}, 11)
    assert extra == (1,1,6)
    print(f"Score, triangle and cleaning checks on {sum(totals.values())+1} graphs")
    print("Eleven sites: one extra point, one exceptional sum, six edge-disjoint triangles")


def fourier_checks():
    # Unnormalized transforms in Z[z]/(z^4+1), z a primitive eighth root.
    G, Y = 8, 4
    grid = list(product(range(G), range(Y)))
    zero = (0, 0, 0, 0)

    def reduce8(c):
        return tuple(c[i]-c[i+4] for i in range(4))

    def mul(a, b):
        c = [0]*8
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                c[i+j] += x*y
        return reduce8(c)

    def conj(a):
        return (a[0], -a[3], -a[2], -a[1])

    def total(values):
        return tuple(map(sum, zip(zero, *values)))

    def dft(f):
        out = {}
        for i,j in grid:
            c = [0]*8
            for (x,y), mass in f.items():
                c[(x*i+2*y*j) % 8] += mass
            out[i,j] = reduce8(c)
        return out

    count = 0
    for labels in product(range(Y), repeat=3):
        U = list(enumerate(labels))
        C = [(i, (i*i+labels[0]) % Y) for i in range(6)]
        hU, hC = dft(Counter(U)), dft(Counter(C))
        for graph, transform in ((U,hU), (C,hC)):
            for j in range(Y):
                assert total(mul(transform[i,j], conj(transform[i,j]))
                             for i in range(G)) == (G*len(graph),0,0,0)
        scores = []
        for sign in (-1,1):
            corr = Counter(((x+sign*a) % G, (y+sign*b) % Y) for x,y in C for a,b in U)
            spec = dft(corr)
            for key in grid:
                assert spec[key] == mul(hC[key], hU[key] if sign == 1 else conj(hU[key]))
            scores.append((corr, spec))
        ((f, hf), (g, hg)) = scores
        # Projection onto G and evaluation at label frequency zero.
        proj = {(x,0): sum(f[x,y]*g[x,y] for y in range(Y)) for x in range(G)}
        hp = dft(proj)
        for i in range(G):
            conv = total(mul(hf[a,b], hg[(i-a) % G, -b % Y]) for a,b in grid)
            assert tuple(G*Y*v for v in hp[i,0]) == conv
        count += 1
    print(f"Exact slice Parseval, correlation and projected products on {count} Fourier examples")


def constants():
    for C in range(2, 50):
        s = 4*C+1
        assert Q(2*C, s) < Q(1,2)
        assert (2 + Q(2,C) + Q(4,s))/4 == Q(1,2)+Q(1,2*C)+Q(1,s)
    for i in (3, 4, 5):
        delta = Q(1,i*i)
        m1, m2 = i**6, i**3
        assert 1-4*delta > Q(1,2)
        assert m2*delta**2 == Q(1,i)
        # (1-x)^r <= 1/(1+r*x) by Bernoulli.
        for x, r in ((delta**2, m1-1), (delta, m2-1)):
            assert (1-x)**r <= 1/(1+r*x) <= Q(1,i)
    print("Block constants and the two thresholds in (9) verified")


if __name__ == "__main__":
    assert __debug__
    character_checks()
    example(1, 5)
    example(2, 337)
    line_checks()
    transfer_checks()
    fourier_checks()
    constants()

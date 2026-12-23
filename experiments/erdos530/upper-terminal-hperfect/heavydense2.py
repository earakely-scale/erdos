#!/usr/bin/env python3
"""HEAVYDENSE2 (Erdos #530, P1i): dense wheel packings (t >= n^2/400, t >= m/200 at the
computed sizes p=17..37 only; Theta(n^2)=Theta(m) for all large p follows from K<=30(p+1), proved in HEAVYDENSE3_K.md) with general
(non-Q-separated) distinct bases, Sidon-including-doubles D', and NO additive four-set in X at all.
Construction (HEAVYDENSE2.md §2): F_{q^2}, q=p^2 (so F_{p^4}); l0 = theta+F_q is a Bose Sidon set mod N=q^2-1.
Wheels = points P of pi = F_p+F_p*theta (P != 0) on 6 distinct pencil lines; columns = F_q-lines through
6 centres Z_k in pi with pi-directions; each line not through 0 is c*l0 for a unique c.
site(P,l) = log P + (-log c_l mod N) + N*e_k  ==  log(P/c_l) (mod N), and P/c_l lies in l0.
Usage: python3 -IB heavydense2.py p [p ...]   (stdout deterministic)."""
import sys, random, itertools

def factor(n):
    f, d = set(), 2
    while d*d <= n:
        while n % d == 0: f.add(d); n //= d
        d += 1
    if n > 1: f.add(n)
    return f

def pmulmod(a, b, f, p):
    # polys as lists low->high, f monic degree 4 given by f[0..3] (x^4 = -sum f_i x^i)
    r = [0]*7
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b): r[i+j] = (r[i+j] + x*y) % p
    for k in range(6, 3, -1):
        c = r[k]
        if c:
            r[k] = 0
            for i in range(4): r[k-4+i] = (r[k-4+i] - c*f[i]) % p
    return r[:4]

def ppow(e, f, p):
    res, base = [1, 0, 0, 0], [0, 1, 0, 0]
    while e:
        if e & 1: res = pmulmod(res, base, f, p)
        base = pmulmod(base, base, f, p); e >>= 1
    return res

def quartic_field(p):
    # deterministic search for a quartic f with T primitive in F_p[T]/(f); exp/log tables on codes
    N = p**4 - 1; pr = factor(N)
    for f in itertools.product(range(p), repeat=4):
        if f[0] == 0: continue
        f = list(f)
        if ppow(N, f, p) != [1, 0, 0, 0]: continue
        if any(ppow(N // r, f, p) == [1, 0, 0, 0] for r in pr): continue
        break
    a0, a1, a2, a3 = f
    exp = [0]*N; log = [-1]*(N+1)
    c0, c1, c2, c3 = 1, 0, 0, 0
    pp, ppp = p*p, p**3
    for k in range(N):
        code = c0 + p*c1 + pp*c2 + ppp*c3
        exp[k] = code; log[code] = k
        top = c3
        c0, c1, c2, c3 = (-top*a0) % p, (c0-top*a1) % p, (c1-top*a2) % p, (c2-top*a3) % p
    assert min(log[1:]) >= 0 and log[0] == -1
    return exp, log

def main(ps):
    print('# HEAVYDENSE2 replay: p, t, n, |X|, M, m, t/m, t/n^2, Xsidon, D_sidon, strays(per base choice)')
    rows = []
    for p in ps:
        rows.append(run(p))
    print('ALL_OK')

# Lemma checks above: X Sidon incl. doubles (integers) => no additive four-set in X at all;
# D' Sidon incl. doubles (integers); (P); 6 columns per wheel; distinct bases; residues injective.

def run(p):
    N = p**4 - 1; q = p*p
    exp, log = quartic_field(p)
    def enc(v): return v[0] + p*v[1] + p*p*v[2] + p**3*v[3]
    def dec(c): return [(c // p**i) % p for i in range(4)]
    def add(a, b): A, B = dec(a), dec(b); return enc([(x+y) % p for x, y in zip(A, B)])
    def sub(a, b): A, B = dec(a), dec(b); return enc([(x-y) % p for x, y in zip(A, B)])
    def mul(a, b):
        if a == 0 or b == 0: return 0
        return exp[(log[a]+log[b]) % N]
    def div(a, b): return 0 if a == 0 else exp[(log[a]-log[b]) % N]
    def frob(a): return 0 if a == 0 else exp[(log[a]*q) % N]   # x -> x^q
    def inFq(a): return frob(a) == a
    theta = enc([0, 1, 0, 0])
    assert not inFq(theta)
    def pi(a, b): return enc([a % p, b % p, 0, 0])            # a + b*theta
    dth = sub(theta, frob(theta))
    def coeff_theta(x):                                         # x = u0 + u1*theta, u0,u1 in F_q
        return div(sub(x, frob(x)), dth)
    # Bose: l0 = theta + F_q is Sidon mod N (checked below on the used sites)
    # centres: 6 points of pi, no three collinear (greedy, deterministic)
    def coll(P, Q, R):
        (a1, b1), (a2, b2), (a3, b3) = P, Q, R
        return ((a2-a1)*(b3-b1) - (a3-a1)*(b2-b1)) % p == 0
    cand = [(a, b) for a in range(p) for b in range(p) if (a, b) != (0, 0)]
    for seed in range(1000):
        rnd = random.Random(1000*p + seed); rnd.shuffle(cand)
        Z = []
        for P in cand:
            if all(not coll(A, B, P) for A, B in itertools.combinations(Z, 2)) and all(not coll((0, 0), A, P) for A in Z):
                Z.append(P)
            if len(Z) == 6: break
        if len(Z) == 6: break
    assert len(Z) == 6
    E = [0, 3, 9, 21, 36, 60]          # 3 * Sidon {0,1,3,7,12,20}
    dirs = [(1, s) for s in range(p)] + [(0, 1)]   # pi-directions 1+s*theta, theta
    lines = {}                         # (k, dir) -> dict
    for k, (za, zb) in enumerate(Z):
        for (wa, wb) in dirs:
            # contains 0 iff Z is an F_p-multiple of w
            if (za*wb - zb*wa) % p == 0: continue
            w = pi(wa, wb); Zc = pi(za, zb)
            u1 = coeff_theta(div(Zc, w))
            c = mul(u1, w)
            assert c != 0 and inFq(u1)
            lines[(k, (wa, wb))] = dict(c=c, d=((-log[c]) % N) + N*E[k], pts=set())
    # wheels: points P of pi\{0} on 6 distinct kept lines (one per pencil)
    wheels = []
    for a in range(p):
        for b in range(p):
            if (a, b) == (0, 0) or (a, b) in Z: continue
            inc = []
            for k, (za, zb) in enumerate(Z):
                da, db = (a - za) % p, (b - zb) % p
                if da == 0: key = (0, 1)
                else:
                    s = db * pow(da, p-2, p) % p; key = (1, s)
                if (k, key) in lines: inc.append((k, key))
            if len(inc) == 6 and not any(coll(Z[i], Z[j], (a, b)) for i, j in itertools.combinations(range(6), 2)):
                wheels.append(((a, b), inc))
    # residues r(P,l) = log(P/c_l) must be injective (X inside the Bose set l0, |l0| = q):
    # min-degree greedy on the conflict graph (two wheels conflict iff they share a residue)
    V = len(wheels)
    res = []
    for (a, b), inc in wheels:
        lp = log[pi(a, b)]
        res.append([(lp - log[lines[l]['c']]) % N for l in inc])
    hit = {}; hitl = {}
    for i, R in enumerate(res):
        assert len(set(R)) == 6
        for r, l in zip(R, wheels[i][1]):
            hit.setdefault(r, []).append(i); hitl.setdefault(r, []).append(l)
    # Lemma (HEAVYDENSE2 §2): per ordered pair of distinct lines, <= 1 collision unless the two
    # F_p-lines rho(pi cap l) and pi cap l' coincide ("coincident pair").  K is computed
    # GEOMETRICALLY over all n0 preselection columns: l, l' coincide iff the full p-point sets
    # {P/c_l : P in pi cap l} are equal; K = number of ordered coincident pairs.
    pre_cols = sorted({l for _, inc in wheels for l in inc})
    n0 = len(pre_cols)
    groups = {}
    for l in pre_cols:
        k1, (wa, wb) = l; za, zb = Z[k1]; c = lines[l]['c']
        key = frozenset(div(pi(za + mu*wa, zb + mu*wb), c) for mu in range(p))
        assert len(key) == p
        groups.setdefault(key, []).append(l)
    coinc = {(l1, l2) for g in groups.values() for l1 in g for l2 in g if l1 != l2}
    Kco = len(coinc)
    perpair = {}
    for lst in hitl.values():
        for l1 in lst:
            for l2 in lst:
                if l1 != l2: perpair[(l1, l2)] = perpair.get((l1, l2), 0) + 1
    Kret = 0
    for pr, cnt in perpair.items():
        if cnt > 1:
            assert pr in coinc, ('lemma fails', p, pr)
            Kret += 1
    assert all(cnt <= p for cnt in perpair.values())
    nbr = [set() for _ in range(V)]
    for lst in hit.values():
        for i in lst:
            nbr[i].update(lst)
    for i in range(V): nbr[i].discard(i)
    sumdeg = sum(len(x) for x in nbr)
    collpairs = sum(len(l)*(len(l)-1) for l in hit.values())
    alive = set(range(V)); chosen = []
    while alive:
        i = min(alive, key=lambda j: (len(nbr[j] & alive), j))
        chosen.append(i); alive -= nbr[i]; alive.discard(i)
    assert len(chosen) * (V + sumdeg) >= V * V        # Turan / Caro-Wei bound for min-degree greedy
    full_V = V
    wheels = [wheels[i] for i in sorted(chosen)]
    cols = sorted({l for _, inc in wheels for l in inc})
    cidx = {l: i for i, l in enumerate(cols)}
    n, t = len(cols), len(wheels)
    D = [lines[l]['d'] for l in cols]
    # (P) and 6 distinct columns per wheel
    seen = set()
    for _, inc in wheels:
        S = sorted(cidx[l] for l in inc); assert len(set(S)) == 6
        for pr in itertools.combinations(S, 2):
            assert pr not in seen; seen.add(pr)
    # D' Sidon including doubles (integers)
    sums = {}
    for i in range(n):
        for j in range(i, n):
            s = D[i] + D[j]; assert s not in sums, ('D not Sidon', p); sums[s] = (i, j)
    # sites
    bases = []; X = []; owner = []
    for (a, b), inc in wheels:
        P = pi(a, b); beta = log[P]; bases.append(beta)
        for l in inc:
            c = lines[l]['c']
            assert inFq(sub(div(P, c), theta))          # P/c in l0
            assert (beta + lines[l]['d'] - log[div(P, c)]) % N == 0
            X.append(beta + lines[l]['d'] + 1); owner.append(len(bases)-1)
    assert len(set(bases)) == t
    assert len(set(X)) == 6*t
    M = max(X); m = M ** 0.5
    xs = sidon_incl_doubles(X)
    assert xs
    assert M <= 62 * p**4 and n <= 6*(p+1)
    print(f'p={p} V={full_V} sum_deg={sumdeg} coll_pairs={collpairs} n0={n0} n0(n0-1)={n0*(n0-1)} K_geom={Kco} K_ret>1={Kret} chosen={t} n_final={n}')
    assert collpairs <= n0*(n0-1) + (p-1)*Kco
    # comparison: same packing and D', other bases; exact stray loads
    S_of = [[cidx[l] for l in inc] for _, inc in wheels]
    st0, mx0 = strays(list(zip(X, owner)))
    L = 1
    while L**16 < M: L += 1                      # L = ceil(m^{1/8}) = ceil(M^{1/16}), exact integers
    assert (L-1)**16 < M <= L**16
    assert st0 == 0 and mx0 == 0 < L**3          # max stray load 0 < T5 (ordinary L^3; final 1024 L^3)
    assert 400 * t >= n * n and (200 * t)**2 >= M  # t >= n^2/400 and t >= m/200 (exact) at these sizes
    out = [('bose', st0, mx0)]
    choices = [('arith', list(range(1, t+1))),
               ('rand', random.Random(7*p).sample(range(1, M+1), t)),
               ('sidon', mian_chowla(t))]
    for name, u in choices:
        Xs = [(u[b] + D[i] + 1, b) for b in range(t) for i in S_of[b]]
        st, mx = strays(Xs)
        out.append((name, st, mx))
    assert tuple((st, mx) for _, st, mx in out) == EXPECTED[p], (p, out)   # reported loads, asserted
    print(f'p={p} L={L} L^3={L**3} comparison max loads vs L^3: '
          + ' '.join(f'{nm}:{mx}{"<" if mx < L**3 else ">="}L^3' for nm, _, mx in out))
    print(f'p={p} t={t} n={n} |X|={6*t} M={M} t/m={t/m:.4f} t/n^2={t/n/n:.4f} Xsidon={xs} Dsidon=True '
          + ' '.join(f'{nm}:strays={st},max={mx}' for nm, st, mx in out))
    return t

# Exact (strays, max load) for bose / arith / rand / sidon, as reported in HEAVYDENSE2.md §4.
EXPECTED = {17: ((0, 0), (62, 9), (0, 0), (1, 1)), 19: ((0, 0), (134, 27), (1, 1), (5, 1)),
            23: ((0, 0), (197, 19), (0, 0), (3, 2)), 29: ((0, 0), (761, 44), (2, 1), (24, 3)),
            31: ((0, 0), (929, 38), (7, 2), (38, 3)), 37: ((0, 0), (2927, 110), (14, 2), (95, 5))}

def sidon_incl_doubles(X):
    X = sorted(X); seen = set()
    for i in range(len(X)):
        xi = X[i]
        for j in range(i, len(X)):
            s = xi + X[j]
            if s in seen: return False
            seen.add(s)
    return True

def mian_chowla(k):
    A = [1]; diffs = {0}
    c = 1
    while len(A) < k:
        c += 1
        nd = {c - a for a in A}
        if nd & diffs or len(nd) < len(A): continue
        diffs |= nd; diffs |= {-x for x in nd}; A.append(c)
    return A

def strays(Xs):
    # Xs: list of (site, wheel); exact count of four-sets x+w=y+z in four distinct wheels, and max site load
    sites = sorted(set(x for x, _ in Xs)); assert len(sites) == len(Xs)
    wh = dict(Xs)
    bysum = {}
    for i in range(len(sites)):
        for j in range(i+1, len(sites)):
            bysum.setdefault(sites[i]+sites[j], []).append((sites[i], sites[j]))
    load = {}; cnt = 0
    for prs in bysum.values():
        if len(prs) < 2: continue
        for (a, b), (c, d) in itertools.combinations(prs, 2):
            if len({wh[a], wh[b], wh[c], wh[d]}) == 4:
                cnt += 1
                for x in (a, b, c, d): load[x] = load.get(x, 0) + 1
    return cnt, max(load.values(), default=0)

if __name__ == '__main__':
    main([int(a) for a in sys.argv[1:]])

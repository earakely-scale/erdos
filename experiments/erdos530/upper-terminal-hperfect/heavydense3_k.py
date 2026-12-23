#!/usr/bin/env python3
"""HEAVYDENSE3_K (Erdos #530, P1k): K = O(p) for HEAVYDENSE2's coincident column pairs.
Paper claim (HEAVYDENSE3_K.md): two columns l != l' (both meeting pi in an F_p-line not through 0)
are geometrically coincident iff they are PARALLEL in pi, and then rho = c_l'/c_l lies in F_p^*.
Hence K = sum over pi-directions w of c_w(c_w - 1) <= 30(p+1), c_w = #used columns of direction w.
This script rebuilds HEAVYDENSE2's construction verbatim (same field, centres, columns, wheels),
asserts that V, n0 and the geometric K agree with heavydense2.log, and asserts:
  (S)  the multiplicative stabiliser {rho in F^*: rho*pi = pi} is exactly F_p^*;
  (C)  geometric coincidence <=> parallel, with rho = c_l'/c_l in F_p^* \\ {1}, and K = sum_w c_w(c_w-1);
  (B)  K <= 30(p+1); per wheel at most 30 coincident-pair collision partners;
       coll_pairs <= n0(n0-1) + 30 V and the Caro-Wei bound t >= V^2/(V + n0(n0-1) + 30V).
Usage: python3 -IB heavydense3_k.py p [p ...]   (stdout deterministic)."""
import sys, os, random, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from heavydense2 import quartic_field

# (V, n0, K_geom) as printed in heavydense2.log (P1i, accepted at d4a03b1c)
HD2 = {17: (62, 72, 246), 19: (90, 84, 310), 23: (177, 108, 410),
       29: (367, 144, 582), 31: (442, 156, 646), 37: (725, 192, 826)}

def run(p):
    N = p**4 - 1; q = p*p
    exp, log = quartic_field(p)
    def enc(v): return v[0] + p*v[1] + p*p*v[2] + p**3*v[3]
    def dec(c): return [(c // p**i) % p for i in range(4)]
    def sub(a, b): A, B = dec(a), dec(b); return enc([(x-y) % p for x, y in zip(A, B)])
    def mul(a, b):
        if a == 0 or b == 0: return 0
        return exp[(log[a]+log[b]) % N]
    def div(a, b): return 0 if a == 0 else exp[(log[a]-log[b]) % N]
    def frob(a): return 0 if a == 0 else exp[(log[a]*q) % N]
    def inFq(a): return frob(a) == a
    theta = enc([0, 1, 0, 0])
    assert not inFq(theta)
    def pi(a, b): return enc([a % p, b % p, 0, 0])
    def in_pi(x): v = dec(x); return v[2] == 0 and v[3] == 0
    dth = sub(theta, frob(theta))
    def coeff_theta(x): return div(sub(x, frob(x)), dth)
    # (S): rho*1 in pi forces rho in pi; then rho*theta in pi only for rho in F_p^*
    stab = [(a, b) for a in range(p) for b in range(p) if (a, b) != (0, 0) and in_pi(mul(pi(a, b), theta))]
    assert sorted(stab) == [(a, 0) for a in range(1, p)], ('stabiliser', p)
    Fp_star = {pi(a, 0) for a in range(1, p)}
    # --- HEAVYDENSE2 construction, verbatim ---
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
    dirs = [(1, s) for s in range(p)] + [(0, 1)]
    lines = {}
    for k, (za, zb) in enumerate(Z):
        for (wa, wb) in dirs:
            if (za*wb - zb*wa) % p == 0: continue
            w = pi(wa, wb); Zc = pi(za, zb)
            u1 = coeff_theta(div(Zc, w))
            c = mul(u1, w)
            assert c != 0 and inFq(u1)
            lines[(k, (wa, wb))] = c
    wheels = []
    for a in range(p):
        for b in range(p):
            if (a, b) == (0, 0) or (a, b) in Z: continue
            inc = []
            for k, (za, zb) in enumerate(Z):
                da, db = (a - za) % p, (b - zb) % p
                if da == 0: key = (0, 1)
                else: key = (1, db * pow(da, p-2, p) % p)
                if (k, key) in lines: inc.append((k, key))
            if len(inc) == 6 and not any(coll(Z[i], Z[j], (a, b)) for i, j in itertools.combinations(range(6), 2)):
                wheels.append(((a, b), inc))
    V = len(wheels)
    pre_cols = sorted({l for _, inc in wheels for l in inc})
    n0 = len(pre_cols)
    def ptset(l):
        k1, (wa, wb) = l; za, zb = Z[k1]
        return frozenset((((za + mu*wa) % p, (zb + mu*wb) % p)) for mu in range(p))
    groups = {}
    for l in pre_cols:
        k1, (wa, wb) = l; za, zb = Z[k1]; c = lines[l]
        key = frozenset(div(pi(za + mu*wa, zb + mu*wb), c) for mu in range(p))
        assert len(key) == p
        groups.setdefault(key, []).append(l)
    coinc = {(l1, l2) for g in groups.values() for l1 in g for l2 in g if l1 != l2}
    K = len(coinc)
    # (C) coincident <=> parallel (and distinct lines of pi), rho in F_p^* \ {1}
    pts = {l: ptset(l) for l in pre_cols}
    assert len(set(pts.values())) == n0                    # used columns are distinct lines of pi
    par = {(l1, l2) for l1 in pre_cols for l2 in pre_cols if l1 != l2 and l1[1] == l2[1]}
    assert coinc == par, ('coincident != parallel', p)
    for (l1, l2) in coinc:
        rho = div(lines[l2], lines[l1])
        assert rho in Fp_star and rho != pi(1, 0)
        assert {pi(*P) for P in pts[l2]} == {mul(rho, pi(*P)) for P in pts[l1]}   # rho(pi cap l) = pi cap l'
    cw = {}
    for l in pre_cols: cw[l[1]] = cw.get(l[1], 0) + 1
    assert all(c <= 6 for c in cw.values()) and len(cw) <= p + 1
    assert K == sum(c*(c-1) for c in cw.values())
    assert K <= 30*(p+1)
    if p in HD2: assert (V, n0, K) == HD2[p], ('HEAVYDENSE2 mismatch', p, V, n0, K)
    # (B) collisions: residues log(P/c_l)
    hit = {}; hitl = {}
    for i, ((a, b), inc) in enumerate(wheels):
        lp = log[pi(a, b)]
        R = [(lp - log[lines[l]]) % N for l in inc]
        assert len(set(R)) == 6
        for r, l in zip(R, inc):
            hit.setdefault(r, []).append(i); hitl.setdefault(r, []).append(l)
    copart = [0]*V; collpairs = 0; co_coll = 0
    for r, lst in hit.items():
        ls = hitl[r]
        collpairs += len(lst)*(len(lst)-1)
        for x in range(len(lst)):
            for y in range(len(lst)):
                if x != y and (ls[x], ls[y]) in coinc:
                    copart[lst[x]] += 1; co_coll += 1
    assert max(copart, default=0) <= 30 and co_coll <= 30*V
    assert collpairs <= n0*(n0-1) + 30*V
    nbr = [set() for _ in range(V)]
    for lst in hit.values():
        for i in lst: nbr[i].update(lst)
    for i in range(V): nbr[i].discard(i)
    alive = set(range(V)); t = 0
    while alive:
        i = min(alive, key=lambda j: (len(nbr[j] & alive), j))
        t += 1; alive -= nbr[i]; alive.discard(i)
    bound_den = V + n0*(n0-1) + 30*V
    assert t * bound_den >= V*V
    print(f'p={p} V={V} n0={n0} K={K} 30(p+1)={30*(p+1)} K/p={K/p:.2f} c_w-hist='
          + ','.join(f'{c}:{sum(1 for x in cw.values() if x == c)}' for c in range(7))
          + f' coll_pairs={collpairs} coincident_coll={co_coll} max_copartners={max(copart)}'
          + f' t_greedy={t} caro_wei_lb={V*V/bound_den:.1f} STAB=Fp* COINC=PARALLEL')

def main(ps):
    print('# HEAVYDENSE3_K replay: coincident column pairs of HEAVYDENSE2 are exactly the parallel pairs')
    for p in ps: run(p)
    print('ALL_OK')

if __name__ == '__main__':
    main([int(x) for x in sys.argv[1:]])

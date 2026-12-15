"""Case (Omega) of oddcycle/NOTES.md §5: exact checks of Lemma W and Theorems P1-P3 of OMEGA.md.

Setting as in split_check.py: C_n, n = 2k+1, generic integer weights a, f(Y) = the maximum-a independent
subset of Y, h(Y) = {v : v in f(Y + v)}.  Only patterns with R = V matter (Corollary Z), so a pattern is
a set D (e = 2) with O = V - D.  A split S of O gives A = D u S, B = D u (O - S), K(S) = h(A) n h(B).

Checked at every R = V pattern and every split, for every rule:
  W   Lemma W: for every edge uv with u in A - B, v in B - A and u, v in K(S), with t = u's and w = v's
      other neighbour and S' = S with the coins of u, v flipped (A' = A - u + v, B' = B - v + u):
      (a) f(A') = f(A + v) and f(B') = f(B + u);  (b) u, v not in K(S');
      (c) w in A => w not in K(S'), t in B => t not in K(S');  (d) w in B => w not in K(S), t in A => t not in K(S).
  P1  Theorem P1: if O induces exactly one edge uv: |K(S)| <= k + 1, = k + 1 only if uv is in K(S), and then
      |K(S')| <= k - 1, with K(S') avoiding t, u, v, w;  so mu(e) <= k.
  P2  Theorem P2: if O induces a matching (no three consecutive O vertices), with j = #edges inside K,
      jbar = #edges inside V - K and X = #pairs with opposite coins whose window {t,u,v,w} misses K:
      2|K| = n + j - jbar, j = #conflict pairs, jbar >= 3X at every split; per pair
      #{S : pair in K} <= #{S : pair counted in X}; and sum_S (jbar - j - 1) >= 0.
  P3  Theorem P3: if O has an edge but no four consecutive vertices: for every unit (S, e), e an O-edge inside
      K(S), the flip S' = S with e's coins flipped has e and the edge from one end of e to a D neighbour
      outside K(S'), these edge pairs are disjoint at each S'; g = jbar - j - 1 is even and
      g >= 2x - j - (j mod 2) at every split (x = #units imaged there); #units = sum_S j; sum_S g >= 0.
  mu  mu(e) <= k at every R = V pattern for n >= 7, and at the P1/P2/P3 patterns for n = 5.
Also reported, not asserted: on matching patterns, whether every split with |K| > k has a conflict pair
whose flip S' gives |K(S)| + |K(S')| <= 2k ("T1"); coverage counts of (Omega) patterns (one O-edge,
O a matching), and the (Omega) patterns by their longest O-run with the largest mu for each length.
--negative-control demands |K(S')| <= k - 2 in P1, jbar >= 4X in P2 and sum_S g >= 2 #units in P3;
that run must fail (rc 1).
Exit code 0 iff no asserted check fails."""
import sys, os, json, argparse, time
from fractions import Fraction as Fr

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import split_check as sc  # noqa: E402

if not __debug__:
    raise RuntimeError("run without -O: the checks use assert")


NEG = False  # --negative-control: demand one more than the theorems give (must fail)


def check_rule(n, a, f):
    k = (n - 1) // 2
    full = (1 << n) - 1
    rot = lambda m: sc.rot(m, n, full)
    bit = lambda v: 1 << (v % n)
    h = sc.h_of(n, f)
    dominant = any(a[y] > a[y - 1] + a[(y + 1) % n] for y in range(n))
    lmax = sum(1 << y for y in range(n) if a[y] > a[y - 1] and a[y] > a[(y + 1) % n])
    st = dict(rv=0, om=0, om1=0, omM=0, oneedge=0, W=0, P1pairs=0, M=0, Mexc=0, T1=0, Mmu=Fr(0), mu=Fr(0), P2=0, P3=0, om3=0)
    fails = []
    for D in range(1 << n):
        O = full & ~D
        oe = O & rot(O)  # bit v set: v and v+1 both in O
        st['rv'] += 1
        omega = (not dominant) and not (D & lmax) and oe != 0
        one = oe.bit_count() == 1
        match = oe != 0 and (oe & rot(oe)) == 0
        c4 = oe & rot(oe) & rot(rot(oe))  # bit v: v, v+1, v+2, v+3 all in O
        p3 = oe != 0 and c4 == 0          # Theorem P3: no four consecutive O vertices (so D is not empty)
        if omega:
            st['om3'] += p3
            st['om'] += 1
            st['om1'] += one
            st['omM'] += match
        st['oneedge'] += one
        st['M'] += match
        Ks = {}
        S = O
        while True:
            Ks[S] = h[D | S] & h[D | (O & ~S)]
            if S == 0:
                break
            S = (S - 1) & O
        tot = 0
        if match:  # Theorem P2 bookkeeping: per pair, #{e in K} vs #{e emptied}; per split j, jbar, X
            pairs = [v0 for v0 in range(n) if oe >> v0 & 1]
            nin = {v0: 0 for v0 in pairs}
            nemp = {v0: 0 for v0 in pairs}
            gsum = 0
        for S, K in Ks.items():
            A, B = D | S, D | (O & ~S)
            tot += K.bit_count()
            conf = []
            for v0 in range(n):
                if not oe >> v0 & 1:
                    continue
                p, q = v0, (v0 + 1) % n
                if not (K >> p & 1 and K >> q & 1):
                    continue
                conf.append(v0)
                # name the ends: u in A - B, v in B - A (opposite coins are forced: Lemma E)
                if A >> p & 1 and not B >> p & 1 and B >> q & 1 and not A >> q & 1:
                    u, v, t, w = p, q, p - 1, q + 1
                elif A >> q & 1 and not B >> q & 1 and B >> p & 1 and not A >> p & 1:
                    u, v, t, w = q, p, q + 1, p - 1
                else:
                    fails.append(('E-coins', D, S, v0))
                    continue
                bu, bv, bt, bw = bit(u), bit(v), bit(t), bit(w)
                A2, B2 = (A & ~bu) | bv, (B & ~bv) | bu
                K2 = Ks[S ^ (bu | bv)]
                ok = f[A2] == f[A | bv] and f[B2] == f[B | bu]          # (a)
                ok &= not K2 & (bu | bv)                                  # (b)
                if A & bw:
                    ok &= not K2 & bw                                     # (c)
                if B & bt:
                    ok &= not K2 & bt
                if B & bw:
                    ok &= not K & bw                                      # (d)
                if A & bt:
                    ok &= not K & bt
                st['W'] += 1
                if not ok:
                    fails.append(('W', D, S, v0))
            c = K.bit_count()
            if match:
                A, B = D | S, D | (O & ~S)
                j = (K & rot(K)).bit_count()
                jbar = (~(K | rot(K)) & full).bit_count()
                X = 0
                for v0 in pairs:
                    m = bit(v0) | bit(v0 + 1)
                    win = m | bit(v0 - 1) | bit(v0 + 2)
                    opp = (A & m).bit_count() == 1
                    if K & m == m:
                        nin[v0] += 1
                    if opp and not K & win:
                        nemp[v0] += 1
                        X += 1
                if not (j == len(conf) and jbar >= (4 if NEG else 3) * X and (j + jbar) % 2 == 1 and 2 * c == n + j - jbar):
                    fails.append(('P2-split', D, S))
                gsum += (jbar - j) - 1
            if one:
                if c > k:
                    v0 = (oe & -oe).bit_length() - 1
                    m = bit(v0) | bit(v0 + 1)
                    win = m | bit(v0 - 1) | bit(v0 + 2)
                    K2 = Ks[S ^ m]
                    if not (c == k + 1 and K & m == m and K2.bit_count() <= k - 1 - NEG and not K2 & win):
                        fails.append(('P1', D, S))
                    st['P1pairs'] += 1
            if match and c > k:
                st['Mexc'] += 1
                if any(Ks[S ^ (bit(v0) | bit(v0 + 1))].bit_count() + c <= 2 * k for v0 in conf):
                    st['T1'] += 1
        if match:
            if any(nin[v0] > nemp[v0] for v0 in pairs) or gsum < 0:
                fails.append(('P2', D))
            st['P2'] += 1
        if p3:  # Theorem P3: units (S, e), e an O-edge inside K(S), imaged at S' = S with e's coins flipped
            used = {}
            xs = {}
            nunits = 0
            for S, K in Ks.items():
                for v0 in range(n):
                    if not (oe >> v0 & 1 and K >> v0 & 1 and K >> (v0 + 1) % n & 1):
                        continue
                    m = bit(v0) | bit(v0 + 1)
                    S2 = S ^ m
                    if D & bit(v0 - 1):     # e's end v0 is next to the D vertex v0 - 1: edge (v0-1, v0)
                        verts, em = m | bit(v0 - 1), bit(v0) | bit(v0 - 1)
                    elif D & bit(v0 + 2):   # else the other end is next to D: edge (v0+1, v0+2)
                        verts, em = m | bit(v0 + 2), bit(v0) | bit(v0 + 1)
                    else:
                        fails.append(('P3-noD', D, S, v0))
                        continue
                    if Ks[S2] & verts or used.get(S2, 0) & em:
                        fails.append(('P3-unit', D, S, v0))
                    used[S2] = used.get(S2, 0) | em
                    xs[S2] = xs.get(S2, 0) + 1
                    nunits += 1
            gsum3 = 0
            jsum = 0
            for S, K in Ks.items():
                j = (K & rot(K)).bit_count()
                jbar = (~(K | rot(K)) & full).bit_count()
                x = xs.get(S, 0)
                g = jbar - j - 1
                jsum += j
                if g % 2 or jbar < 2 * x or g < 2 * x - j - (j % 2):
                    fails.append(('P3-split', D, S))
                gsum3 += g
            if nunits != jsum or gsum3 < 0 or (NEG and nunits and gsum3 < 2 * nunits):
                fails.append(('P3', D))
            st['P3'] += 1
        mu = Fr(tot, len(Ks))
        if omega:  # longest run of consecutive O vertices (n if O = V)
            L, run = 0, 0
            for i in range(2 * n):
                run = run + 1 if O >> (i % n) & 1 else 0
                L = max(L, min(run, n))
            st[('omL', L)] = st.get(('omL', L), 0) + 1
            st[('omLmu', L)] = max(st.get(('omLmu', L), Fr(0)), mu)
        st['mu'] = max(st['mu'], mu)
        if match:
            st['Mmu'] = max(st['Mmu'], mu)
        if mu > k and (one or match or p3 or n >= 7):
            fails.append(('mu', D, mu))
    return st, fails


def job(args):
    n, idx, seed = args
    _, a, f, _ = sc.draw_rule(n, idx, seed)
    st, fails = check_rule(n, a, f)
    return idx, a, st, fails


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('n', type=int)
    ap.add_argument('--rules', help='with --weights: the rule classes (JSON, ../cmax/logs/rules7.json)')
    ap.add_argument('--weights', help='integer weight vectors, one per class (oddcycle/rules7_weights.json)')
    ap.add_argument('--random', type=int, default=0)
    ap.add_argument('--seed', type=int, default=530)
    ap.add_argument('--jobs', type=int, default=4)
    ap.add_argument('--negative-control', action='store_true',
                    help='demand |K(S\')| <= k - 2 in P1, jbar >= 4X in P2, sum g >= 2 #units in P3; the run must then fail (rc 1)')
    args = ap.parse_args()
    global NEG
    NEG = args.negative_control
    n = args.n
    assert n % 2 == 1 and n >= 5
    k = (n - 1) // 2
    t0 = time.time()
    print(f'omega_check n={n} k={k}', flush=True)
    items = []
    if args.weights:
        W = json.load(open(args.weights))
        R = json.load(open(args.rules)) if args.rules else None
        for i, a in enumerate(W):
            f = sc.rule_from_weights(n, a)
            if R is not None:
                assert f == R[i], ('weights do not rebuild rule', i)
            items.append((i, a, f))
        res = [(i, a) + check_rule(n, a, f) for i, a, f in items]
    else:
        from concurrent.futures import ProcessPoolExecutor
        with ProcessPoolExecutor(args.jobs) as ex:
            res = list(ex.map(job, [(n, i, args.seed) for i in range(args.random)], chunksize=4))
    tot = {}
    nfail = 0
    for idx, a, st, fails in res:
        for key, val in st.items():
            tot[key] = max(tot.get(key, Fr(0)), val) if isinstance(val, Fr) else tot.get(key, 0) + val
        if fails:
            nfail += 1
            print('FAIL rule', idx, a, fails[:3], flush=True)
    print(f'rules {len(res)}; R=V patterns {tot["rv"]}; (Omega) patterns {tot["om"]}, of which one O-edge '
          f'(Theorem P1) {tot["om1"]}, O a matching {tot["omM"]}')
    print(f'Lemma W instances checked {tot["W"]}; P1 excess splits paired {tot["P1pairs"]}; '
          f'one-O-edge patterns {tot["oneedge"]}')
    print(f'O-matching patterns {tot["M"]} (Theorem P2 checked on {tot["P2"]}): max mu {tot["Mmu"]}, '
          f'excess splits {tot["Mexc"]}, with a T1 flip {tot["T1"]}')
    print(f'Theorem P3 (no four consecutive O vertices) checked on {tot["P3"]} patterns, '
          f'{tot["om3"]} of them (Omega)')
    Ls = sorted(key[1] for key in tot if isinstance(key, tuple) and key[0] == 'omL')
    print('(Omega) patterns by longest O-run L: ' + ', '.join(
        f'L={L}: {tot[("omL", L)]} (max mu {tot[("omLmu", L)]})' for L in Ls) + '; L <= 3 is Theorem P3')
    print(f'max mu {tot["mu"]}; rules with a failure: {nfail}; time {time.time() - t0:.1f} s')
    print('ALL CHECKS PASSED' if nfail == 0 else 'FAILURES', flush=True)
    sys.exit(1 if nfail else 0)


if __name__ == '__main__':
    main()

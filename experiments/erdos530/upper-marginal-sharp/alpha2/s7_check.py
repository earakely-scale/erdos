#!/usr/bin/env python3
"""Checks for S7.md (Conjecture S7 on odd cycles; task t-920f518374).  Standard library only, exact integers.

H = C_n, edge j = {j, j+1 mod n}.  A rule is an edge list followed by a vertex list (NOTES.md section 4);
pv(Y) = {v : v in f(Y + v)}, and for a full-support pattern (I, D = V - I) the split sum is
sum_{S subset D} |pv(I + S) & pv(V - S)|.  S7 on C_n says the split sum is at most 2 * 2^|D|.

Subcommands
  c5      the maximum-a rule from logs/cycle.log on C_5 has largest full-support split average 17/8.
  bound   pure-Python re-implementation of s7_exhaust.c's exhaustive mode on C_5 and C_7: every edge order
          with edge 0 first, every I, the vertex-order-free bound of S7.md Lemma 1.  Expects max 9/4 on C_5
          and max 2 on C_7.
  sep     the C_7 abstract rule of S7.md section 3: at I = 73 the splits that separate the top edge average 5/2,
          the others 1/2, so the whole split average is 3/2.
  phases  S7.md Lemma 2 (closed form of K when both copies have an edge), checked split by split on every edge
          list of C_7 (edge 0 first) and on 300 random edge lists of C_9.
  xcheck  RULES random abstract rules and RULES random maximum-a rules per n: the exact split sums of every
          I from alpha2_check.py equal those printed by `s7_exhaust N x` (C, from the definitions), and the
          C program confirms the Lemma 1 bound split by split.
  lemmad  S7.md section 4 Lemma D: the vertex-order-free bound on |K & A| (A = alternating set through the last
          listed edge) over every edge order of C_5 (max 19/16) and C_7 (max 1), as `s7_exhaust N d`; then RULES
          random abstract + RULES maximum-a rules on C_5, C_7, C_9, exact split sums of |K & A| (<= 1 for n >= 7)
          and |K & B| (<= 1, Lemma C on the independent B = V - A); at every I containing the last edge e*, the
          claims of Lemma D_I split by split and its Lemma C swap (injective, into K & A = 0), for every n.
  frac    S7.md section 3 fractional bound: on C_n (n = 2k+1) the n independent sets C_i = {i, i+2, ..., i+2k-2}
          cover every vertex exactly k times; for RULES random abstract + RULES random maximum-a rules per n and
          every I, each split sum of |K & C_i| is at most 2^|D| (Lemma C) and they add up to k times the split sum
          of |K|, so every split average is at most n/k = 2 + 1/k.
  losing  S7.md section 5 (losing-edge reduction, cx-north-wren 41401): for RULES random abstract + RULES maximum-a
          rules per n and every I, "every edge e has f(I + e) = e" holds exactly when W1 and W2 hold; when some edge
          loses, K equals the K of the path rule without that edge split by split (so the bipartite bound 2 applies);
          the patterns left open are independent with cyclic gaps >= 3; prints their split averages by |I|.  Lemma T:
          when the top three edges form a path around e_1 and I holds its outer ends (and misses e_1), K = e_1 on
          every split.
  monosep S7.md section 6 (mono/separating identity): for RULES random abstract + RULES maximum-a rules per n and
          every I missing the top edge e_1, split by split: [v in K] does not change when v's coin flips, K lies in
          e_1 when e_1 is inside a copy, and on the splits separating e_1, K - e_1 is the path rule's and |K & e_1| is
          the two endpoint terms; per I: the non-separating splits' sum of |K| equals the separating splits' sum of
          |K & e_1|, so the split sum is the separating sum of |K| + |K & e_1|; prints that average's maximum.
  sepfrac S7.md section 7 (bound 2 + 1/(2k)): the families C1[j], C2[j] of the proof are independent, avoid the end
          neighbours and cover the odd/even path positions k-1/k times (k <= KMAX); the point q = 1/k,
          alpha = beta = (k+1)/(2k) meets every inequality used (k <= 8).  For RULES random abstract + RULES
          maximum-a rules per n and every I missing e_1: Lemma C on B over the separating splits, Lemma C on
          u + C1[j] and w + C2[j] over all splits and their separating form, the multiplicity identity, and
          k * (separating sum) <= 4k * half + (sum over B) <= (4k+1) * half; split by split a + b + |K & A_int| <= 2,
          and a = b = 1 puts K - e_1 inside {p_1, p_2k-1}.
  tail    S7.md section 8 (cx-north-wren's proof for n >= 13): for RULES random abstract (half of them with e_1 next to
          the vertex left uncovered by F, so that case (b) occurs) + RULES maximum-a rules on C_13, C_15 or C_17, every
          uncovered x, every I missing V(F) and MEET random I meeting V(F): Steps 1-5 split by split (x in K forces F
          to separate; never when I meets V(F); P(x in K) <= 2^-|F|; Lemma C swap for A; the event and its mirror have
          probability >= 1/64, K & A = 0 and no swap preimage), and the S7 bound.
  draws   replays the splitmix64 Fisher-Yates draws of `s7_exhaust N r COUNT SEED [SECOND]` for every run in LOG
          (default logs/s7_sample_13_15_17.log), checks each logged worst order is one of its run's draws, and counts
          draws against distinct edge lists per n (S7.md section 2).
"""
import argparse, os, random, subprocess, sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from alpha2_check import rule_from_orders, rule, pivots, edges, generic_a, full_support_max, PC  # noqa: E402


def cycle_adj(n):
    return tuple((1 << ((v + 1) % n)) | (1 << ((v - 1) % n)) for v in range(n))


def edge_list(n, order):
    """Edge indices -> the (u, v) pairs alpha2_check expects (u < v)."""
    return [tuple(sorted((j, (j + 1) % n))) for j in order]


def split_sums(n, pv):
    full, out = (1 << n) - 1, []
    for I in range(1 << n):
        D, tot = full & ~I, 0
        S = D
        while True:
            tot += PC[pv[I | S] & pv[I | (D & ~S)]]
            if S == 0:
                break
            S = (S - 1) & D
        out.append(tot)
    return out


def cmd_c5(args):
    adj = cycle_adj(5)
    a = [486850, 341915, 87249, 239551, 586191]  # alpha2 logs/cycle.log, C_5 witness
    w, I = full_support_max(5, pivots(5, rule(adj, a)))
    print(f"C_5, a = {a}: largest full-support split average = {w} at I = {I:#b}")
    assert w == Fraction(17, 8)
    print("c5: OK")
    return 0


def alt_set(n, j):
    """S7.md section 4: the k+1 vertices j+1, j+3, ..., j+2k+1 = j; the only H-edge inside is edge j."""
    return sum(1 << ((j + 1 + 2 * i) % n) for i in range(n // 2 + 1))


def bound_max(n, lemd=False):
    """Exhaustive vertex-order-free bound (S7.md Lemma 1), all edge orders with edge 0 first.
    With lemd, the bound on |K & A| for A = alt_set(n, last edge) (Lemma D, bound 1 instead of 2)."""
    from itertools import permutations
    full = (1 << n) - 1
    em = [(1 << j) | (1 << ((j + 1) % n)) for j in range(n)]
    best, bad, orders = Fraction(0), 0, 0
    for rest in permutations(range(1, n)):
        order = (0,) + rest
        A = alt_set(n, order[-1]) if lemd else full
        top = []
        for Y in range(1 << n):
            t = next((j for j in order if em[j] & Y == em[j]), None)
            top.append(t)
        pvE = []
        for Y in range(1 << n):
            pvE.append(0 if top[Y] is None else
                       sum(1 << v for v in range(n) if em[top[Y | (1 << v)]] >> v & 1))
        for I in range(1 << n):
            D, tot = full & ~I, 0
            S = D
            while True:
                T = D & ~S
                X, Xp = I | S, I | T
                assert top[X] is not None or top[Xp] is not None  # odd cycle: not both edgeless
                if top[X] is not None and top[Xp] is not None:
                    k = PC[pvE[X] & pvE[Xp] & A]
                elif top[X] is None:
                    k = (X & A & pvE[Xp] != 0) + PC[em[top[Xp]] & T & A]
                else:
                    k = (Xp & A & pvE[X] != 0) + PC[em[top[X]] & S & A]
                tot += k
                if S == 0:
                    break
                S = (S - 1) & D
            r = Fraction(tot, 1 << PC[D])
            bad += r > (1 if lemd else 2)
            best = max(best, r)
        orders += 1
    return orders, best, bad


def cmd_bound(args):
    ok = True
    for n, want in ((5, Fraction(9, 4)), (7, Fraction(2))):
        orders, best, bad = bound_max(n)
        print(f"C_{n}: {orders} edge orders, max bound {best}, (order, I) above 2: {bad}", flush=True)
        ok &= best == want and (bad > 0) == (n == 5)
    print("bound:", "OK" if ok else "FAIL")
    return 0 if ok else 1


def cmd_xcheck(args):
    rng, ok = random.Random(args.seed), True
    for n in args.n:
        adj = cycle_adj(n)
        rules, lines = [], []
        for r in range(2 * args.rules):
            if r < args.rules:  # abstract priority rule
                order, vord = list(range(n)), list(range(n))
                rng.shuffle(order)
                rng.shuffle(vord)
            else:  # maximum-a rule: edges by a-sum, vertices by a
                a = generic_a(adj, rng)
                order = sorted(range(n), key=lambda j: -(a[j] + a[(j + 1) % n]))
                vord = sorted(range(n), key=lambda v: -a[v])
                assert rule(adj, a) == rule_from_orders(adj, edge_list(n, order), vord)
            rules.append((order, vord))
            lines.append(" ".join(map(str, order + vord)))
        out = subprocess.run([args.exe, str(n), "x"], input="\n".join(lines) + "\n", capture_output=True,
                             text=True, check=True)
        got = [list(map(int, ln.split())) for ln in out.stdout.splitlines()]
        assert len(got) == len(rules), (len(got), len(rules))
        worst = Fraction(0)
        for (order, vord), g in zip(rules, got):
            want = split_sums(n, pivots(n, rule_from_orders(adj, edge_list(n, order), vord)))
            if g != want:
                ok = False
                print(f"MISMATCH on C_{n}: order {order} vertices {vord}")
            full = (1 << n) - 1
            worst = max(worst, max(Fraction(t, 1 << PC[full & ~I]) for I, t in enumerate(want)))
        print(f"C_{n}: {args.rules} abstract + {args.rules} maximum-a rules, C exact sums == alpha2_check sums: "
              f"{ok}; {out.stderr.strip()}; largest split average {worst}", flush=True)
    print("xcheck:", "OK" if ok else "FAIL")
    return 0 if ok else 1


def cmd_sep(args):
    n, adj = 7, cycle_adj(7)
    E = [(4, 5), (1, 2), (2, 3), (0, 1), (5, 6), (3, 4), (0, 6)]
    order, I = [0, 6, 1, 5, 2, 4, 3], 73
    pv = pivots(n, rule_from_orders(adj, E, order))
    (u, w), D = E[0], ((1 << n) - 1) & ~I
    assert D >> u & 1 and D >> w & 1
    sep = same = ns = nsame = 0
    S = D
    while True:
        k = PC[pv[I | S] & pv[I | (D & ~S)]]
        if (S >> u & 1) != (S >> w & 1):
            sep, ns = sep + k, ns + 1
        else:
            same, nsame = same + k, nsame + 1
        if S == 0:
            break
        S = (S - 1) & D
    a, b = Fraction(sep, ns), Fraction(same, nsame)
    print(f"C_7, edges {E}, vertices {order}, I = {I:#b}: separating splits average {a}, the others {b}, all {(a + b) / 2}")
    assert a == Fraction(5, 2) and b == Fraction(1, 2)
    print("sep: OK")
    return 0


def lemma2_K(n, em, rank, I, S, T, top):
    """K from S7.md Lemma 2, given that X = I + S and X' = I + T both contain an edge."""
    X, Xp = I | S, I | T
    e, ep = top[X], top[Xp]
    if e == ep:
        return em[e]
    if rank[ep] < rank[e]:  # make e the higher-ranked of the two, exchanging the roles of the copies
        X, Xp, S, T, e, ep = Xp, X, T, S, ep, e
    W = 0
    for j in range(n):
        if rank[j] < rank[e]:
            assert PC[em[j] & S] == 1 and PC[em[j] & T] == 1  # Lemma 2(a)
            W |= em[j]
    PS = 0
    for v in range(n):
        if (em[e] & S) >> v & 1:
            for j in (v, (v - 1) % n):  # the two edges at v
                if rank[j] < rank[ep] and not (em[j] & ~(1 << v)) & S:
                    PS |= 1 << v
    return (em[e] & em[ep]) | PS | (em[ep] & T & W)


def check_lemma2(n, order):
    full = (1 << n) - 1
    em = [(1 << j) | (1 << ((j + 1) % n)) for j in range(n)]
    rank = [0] * n
    for r, j in enumerate(order):
        rank[j] = r
    top = [next((j for j in order if em[j] & Y == em[j]), None) for Y in range(1 << n)]
    pv = [0 if top[Y] is None else sum(1 << v for v in range(n) if em[top[Y | (1 << v)]] >> v & 1)
          for Y in range(1 << n)]
    count = 0
    for I in range(1 << n):
        D = full & ~I
        S = D
        while True:
            T = D & ~S
            if top[I | S] is not None and top[I | T] is not None:
                assert pv[I | S] & pv[I | T] == lemma2_K(n, em, rank, I, S, T, top), (order, I, S)
                count += 1
            if S == 0:
                break
            S = (S - 1) & D
    return count


def cmd_phases(args):
    from itertools import permutations
    splits = sum(check_lemma2(7, (0,) + rest) for rest in permutations(range(1, 7)))
    print(f"C_7: Lemma 2 agrees with K on all 720 edge lists, {splits} splits with both copies edged", flush=True)
    rng, splits = random.Random(args.seed), 0
    for _ in range(300):
        order = list(range(9))
        rng.shuffle(order)
        splits += check_lemma2(9, order)
    print(f"C_9: Lemma 2 agrees with K on 300 random edge lists, {splits} splits with both copies edged")
    print("phases: OK")
    return 0


def cmd_frac(args):
    rng = random.Random(args.seed)
    for n in args.n:
        k, adj, full = (n - 1) // 2, cycle_adj(n), (1 << n) - 1
        C = [sum(1 << ((i + 2 * j) % n) for j in range(k)) for i in range(n)]
        for c in C:  # independent in C_n
            assert all(not (c >> v & 1 and c & adj[v]) for v in range(n))
        assert all(sum(c >> v & 1 for c in C) == k for v in range(n))  # each vertex in exactly k of them
        worst, tight = Fraction(0), 0
        for r in range(2 * args.rules):
            if r < args.rules:
                order, vord = list(range(n)), list(range(n))
                rng.shuffle(order)
                rng.shuffle(vord)
            else:
                a = generic_a(adj, rng)
                order = sorted(range(n), key=lambda j: -(a[j] + a[(j + 1) % n]))
                vord = sorted(range(n), key=lambda v: -a[v])
            pv = pivots(n, rule_from_orders(adj, edge_list(n, order), vord))
            for I in range(1 << n):
                D = full & ~I
                tot, per = 0, [0] * n
                S = D
                while True:
                    K = pv[I | S] & pv[I | (D & ~S)]
                    tot += PC[K]
                    for i, c in enumerate(C):
                        per[i] += PC[K & c]
                    if S == 0:
                        break
                    S = (S - 1) & D
                assert max(per) <= 1 << PC[D], (n, order, vord, I)  # Lemma C for each C_i
                assert sum(per) == k * tot
                assert k * tot <= n << PC[D]  # average <= 2 + 1/k
                avg = Fraction(tot, 1 << PC[D])
                worst = max(worst, avg)
                tight += max(per) == 1 << PC[D]
        print(f"C_{n}: {args.rules} abstract + {args.rules} maximum-a rules, every I: Lemma C holds for all {n} "
              f"sets C_i, sum_i = {k} * split sum; bound 2 + 1/{k} = {Fraction(n, k)}; largest split average "
              f"{worst}; (rule, I) with some C_i tight: {tight}", flush=True)
    print("frac: OK")
    return 0


def lemma_d_inside(n, f, pv, A, em, I):
    """S7.md section 4, Lemma D_I, split by split at one I containing e*.  Claim 1: f(X) = e* or f(X') = e*
    gives |K & A| <= 1.  Claim 2: f(X + t) = e* gives f(X) = e* (t in T), and f(X' + s) = e* gives f(X') = e*.
    Then every split with |K & A| = 2 has K & A = {s, t}, s in S, t in T, and S - s + t has K & A = 0, injectively.
    Returns the number of swaps."""
    full = (1 << n) - 1
    D = full & ~I
    KA, img = {}, set()
    S = D
    while True:
        KA[S] = pv[I | S] & pv[I | (D & ~S)] & A
        if S == 0:
            break
        S = (S - 1) & D
    for S, K in KA.items():
        T = D & ~S
        X, Xp = I | S, I | T
        if f[X] == em or f[Xp] == em:
            assert PC[K] <= 1  # claim 1
        for v in range(n):
            if T >> v & 1 and f[X | 1 << v] == em:
                assert f[X] == em  # claim 2
            if S >> v & 1 and f[Xp | 1 << v] == em:
                assert f[Xp] == em  # claim 2, mirror
        assert PC[K] <= 2
        if PC[K] == 2:
            s_, t_ = K & S, K & T
            assert PC[s_] == 1 and PC[t_] == 1
            St = (S & ~s_) | t_
            assert KA[St] == 0 and St not in img
            img.add(St)
    return len(img)


def cmd_lemmad(args):
    ok = True
    for n, want in ((5, Fraction(19, 16)), (7, Fraction(1))):
        orders, best, bad = bound_max(n, lemd=True)
        print(f"C_{n}: {orders} edge orders, Lemma D bound max {best}, (order, I) above 1: {bad}", flush=True)
        ok &= best == want and (bad > 0) == (n == 5)
    rng = random.Random(args.seed)
    for n in args.n:
        adj, full, worst, worstC, tot = cycle_adj(n), (1 << n) - 1, Fraction(0), Fraction(0), 0
        inside = swaps = 0
        for r in range(2 * args.rules):
            order, vord = list(range(n)), list(range(n))
            if r < args.rules:
                rng.shuffle(order)
                rng.shuffle(vord)
            else:
                a = generic_a(adj, rng)
                order = sorted(range(n), key=lambda j: -(a[j] + a[(j + 1) % n]))
                vord = sorted(range(n), key=lambda v: -a[v])
            f = rule_from_orders(adj, edge_list(n, order), vord)
            pv = pivots(n, f)
            A = alt_set(n, order[-1])
            B = full & ~A
            em = (1 << order[-1]) | (1 << (order[-1] + 1) % n)  # e*, the last listed edge
            assert all(not (B >> v & 1 and B & adj[v]) for v in range(n))  # B independent
            assert sum(1 for v in range(n) if A >> v & 1 and A & adj[v]) == 2  # A: one edge, the last one
            for I in range(1 << n):
                D = full & ~I
                sa = sb = 0
                S = D
                while True:
                    K = pv[I | S] & pv[I | (D & ~S)]
                    sa += PC[K & A]
                    sb += PC[K & B]
                    if S == 0:
                        break
                    S = (S - 1) & D
                den = 1 << PC[D]
                assert sb <= den  # Lemma C on B
                if I & em == em:  # S7.md section 4, Lemma D_I (e* inside I), every n
                    assert sa <= den
                    swaps += lemma_d_inside(n, f, pv, A, em, I)
                    inside += 1
                worst, worstC = max(worst, Fraction(sa, den)), max(worstC, Fraction(sa + sb, den))
                if n >= 7:
                    assert sa <= den, (n, order, vord, I)  # Lemma D
                tot += 1
        print(f"C_{n}: {args.rules} abstract + {args.rules} maximum-a rules, {tot} (rule, I), exact: largest split "
              f"average of |K & A| = {worst}, of |K & B| <= 1 (Lemma C), of |K| = {worstC}; Lemma D_I (e* inside I): "
              f"{inside} (rule, I), claims 1-2 split by split, {swaps} injective swaps into K & A = 0", flush=True)
        ok &= (worst > 1) == (n == 5)
    print("lemmad:", "OK" if ok else "FAIL")
    return 0 if ok else 1


def cmd_losing(args):
    """S7.md section 5: the losing-edge reduction and the shape of the patterns it leaves open."""
    rng = random.Random(args.seed)
    for n in args.n:
        adj, full = cycle_adj(n), (1 << n) - 1
        em = [(1 << j) | (1 << (j + 1) % n) for j in range(n)]
        reduced = open_ = tight = shape = n_t = 0
        by_size = {}
        for r in range(2 * args.rules):
            order, vord = list(range(n)), list(range(n))
            if r < args.rules:
                rng.shuffle(order)
                rng.shuffle(vord)
            else:
                a = generic_a(adj, rng)
                order = sorted(range(n), key=lambda j: -(a[j] + a[(j + 1) % n]))
                vord = sorted(range(n), key=lambda v: -a[v])
            rank = {e: i for i, e in enumerate(order)}
            last = order[-1]
            f = rule_from_orders(adj, edge_list(n, order), vord)
            pv, paths = pivots(n, f), {}
            f0 = order[0]
            path3 = set(order[:3]) == {(f0 - 1) % n, f0, (f0 + 1) % n}
            for I in range(1 << n):
                # Lemma T: top three edges = the path f0-1 .. f0+2, I holds both outer ends and misses e_1
                lemma_t = path3 and I >> ((f0 - 1) % n) & 1 and I >> ((f0 + 2) % n) & 1 and not I & em[f0]
                n_t += bool(lemma_t)
                losers = [e for e in order if f[I | em[e]] != em[e]]
                # characterization: every edge wins on I + e  <=>  (W1) the only edge inside I, if any, is the last
                # one, and (W2) every v in I has e_{v-2} before e_{v-1} and e_{v+1} before e_v
                w1 = all(e == last for e in range(n) if I & em[e] == em[e])
                w2 = all(rank[(v - 2) % n] < rank[(v - 1) % n] and rank[(v + 1) % n] < rank[v]
                         for v in range(n) if I >> v & 1)
                assert (not losers) == (w1 and w2), (n, order, I)
                D = full & ~I
                tot, S = 0, D
                if losers:
                    e = losers[0]
                    if e not in paths:  # the path rule: e deleted from the edge list, same vertex list
                        paths[e] = pivots(n, rule_from_orders(adj, edge_list(n, [x for x in order if x != e]), vord))
                    pg = paths[e]
                while True:
                    X, Xp = I | S, I | (D & ~S)
                    K = pv[X] & pv[Xp]
                    if lemma_t:
                        assert K == em[f0], (n, order, vord, I, S)  # Lemma T: K = e_1 on every split
                    if losers:
                        assert K == pg[X] & pg[Xp], (n, order, vord, I, S)  # same K split by split
                    tot += PC[K]
                    if S == 0:
                        break
                    S = (S - 1) & D
                if losers:
                    assert tot <= 2 << PC[D]  # bipartite case (NOTES.md section 2)
                    reduced += 1
                    continue
                if I & em[order[0]] or I & em[last] == em[last]:
                    continue  # top-edge lemma / Lemma D_I
                # open pattern: I independent, cyclic gaps >= 3, both outer neighbours of e* outside I
                assert all(not (I >> v & 1 and I & adj[v]) for v in range(n))
                assert all(not (I >> v & 1 and I >> ((v + 2) % n) & 1) for v in range(n))
                assert not (I >> ((last - 1) % n) & 1 or I >> ((last + 2) % n) & 1)
                open_ += 1
                avg = Fraction(tot, 1 << PC[D])
                if n >= 7:
                    assert avg <= 2, (n, order, vord, I)
                m = by_size.setdefault(PC[I], [0, Fraction(0), 0])
                m[0] += 1
                m[1] = max(m[1], avg)
                m[2] += avg == 2
                if avg == 2:
                    tight += 1
                    f0 = order[0]  # shape: top three edges form the path f0-1, f0, f0+1, f0+2 and I has its two ends
                    shape += (set(order[:3]) == {(f0 - 1) % n, f0, (f0 + 1) % n}
                              and I >> ((f0 - 1) % n) & 1 and I >> ((f0 + 2) % n) & 1)
        sizes = "; ".join(f"|I| = {s}: {c} patterns, max {mx}, tight {t}" for s, (c, mx, t) in sorted(by_size.items()))
        print(f"C_{n}: {args.rules} abstract + {args.rules} maximum-a rules: characterization W1+W2 holds at every I; "
              f"{reduced} (rule, I) with a losing edge, K equal to the path rule's split by split; {open_} open "
              f"(rule, I) (I independent, gaps >= 3): {sizes}; tight open (rule, I): {tight}, of which {shape} have "
              f"the top three edges forming a path whose two outer ends lie in I; Lemma T (K = e_1 on every split) at {n_t} (rule, I)",
              flush=True)
    print("losing: OK")
    return 0


def cmd_monosep(args):
    """S7.md section 6: the mono/separating identity for the top edge e_1 = {u, w}."""
    rng = random.Random(args.seed)
    for n in args.n:
        adj, full = cycle_adj(n), (1 << n) - 1
        em = [(1 << j) | (1 << (j + 1) % n) for j in range(n)]
        pats = flips = 0
        worst = Fraction(0)
        for r in range(2 * args.rules):
            order, vord = list(range(n)), list(range(n))
            if r < args.rules:
                rng.shuffle(order)
                rng.shuffle(vord)
            else:
                a = generic_a(adj, rng)
                order = sorted(range(n), key=lambda j: -(a[j] + a[(j + 1) % n]))
                vord = sorted(range(n), key=lambda v: -a[v])
            f = rule_from_orders(adj, edge_list(n, order), vord)
            g = rule_from_orders(adj, edge_list(n, order[1:]), vord)  # path rule on C_n - e_1
            pv, pg = pivots(n, f), pivots(n, g)
            e1 = em[order[0]]
            u, w = order[0], (order[0] + 1) % n
            for I in range(1 << n):
                if I & e1:
                    continue  # top-edge lemma
                D = full & ~I
                mono = sep_e1 = sep_q = tot = 0
                S = D
                while True:
                    X, Xp = I | S, I | (D & ~S)
                    K = pv[X] & pv[Xp]
                    tot += PC[K]
                    T = D & ~S
                    for v in range(n):  # [v in K] does not depend on v's own coin
                        if D >> v & 1:
                            S2 = S ^ (1 << v)
                            K2 = pv[I | S2] & pv[I | (D & ~S2)]
                            assert (K >> v & 1) == (K2 >> v & 1), (n, order, vord, I, S, v)
                            flips += 1
                    if (S & e1) == e1 or (T & e1) == e1:
                        assert K & ~e1 == 0, (n, order, vord, I, S)  # mono split: K inside e_1
                        mono += PC[K]
                    else:
                        assert K & ~e1 == pg[X] & pg[Xp] & ~e1, (n, order, vord, I, S)  # path rule off e_1
                        Xu, Xw = (X, Xp) if S >> u & 1 else (Xp, X)  # the copies holding u and w
                        assert PC[K & e1] == (g[Xu] >> u & 1) + (g[Xw] >> w & 1), (n, order, vord, I, S)
                        sep_e1 += PC[K & e1]
                        sep_q += PC[K] + PC[K & e1]
                    if S == 0:
                        break
                    S = (S - 1) & D
                assert mono == sep_e1 and tot == sep_q, (n, order, vord, I)  # the identity
                pats += 1
                q = Fraction(sep_q, 1 << (PC[D] - 1))  # average over the separating splits
                worst = max(worst, q)
                if n >= 7:
                    assert q <= 4, (n, order, vord, I)
        print(f"C_{n}: {args.rules} abstract + {args.rules} maximum-a rules, {pats} (rule, I) with I missing e_1: "
              f"[v in K] is invariant under flipping v ({flips} flips); K inside e_1 on every non-separating split; "
              f"on separating splits K - e_1 equals the path rule's and |K & e_1| = [u in g(X_u)] + [w in g(X_w)]; "
              f"sum over non-separating splits of |K| = sum over separating splits of |K & e_1| at every I; "
              f"largest separating average of |K| + |K & e_1|: {worst} (4 <=> split average 2)", flush=True)
    print("monosep: OK")
    return 0


def sepfrac_families(k):
    """S7.md section 7: path positions 1..2k-1 (p_0 = w, p_2k = u).  C1[j] = {1, 3, ..., 2j-1} + {2j+2, ..., 2k-2}
    (j = 0..k-1) avoid p_2k-1 (the neighbour of u); C2[j] is the mirror image v -> 2k - v and avoids p_1."""
    C1 = [set(range(1, 2 * j, 2)) | set(range(2 * j + 2, 2 * k - 1, 2)) for j in range(k)]
    C2 = [{2 * k - v for v in c} for c in C1]
    return C1, C2


def cmd_sepfrac(args):
    """S7.md section 7: separating-split fractional bound 4 + 1/k, i.e. split average <= 2 + 1/(2k)."""
    # (1) the counting identity behind the proof, for every k up to --kmax
    for k in range(2, args.kmax + 1):
        C1, C2 = sepfrac_families(k)
        mult = [0] * (2 * k)
        for c in C1 + C2:
            assert c <= set(range(1, 2 * k)) and all(v + 1 not in c for v in c)  # independent in the path
            for v in c:
                mult[v] += 1
        assert all(2 * k - 1 not in c for c in C1) and all(1 not in c for c in C2)
        assert all(mult[v] == (k - 1 if v % 2 else k) for v in range(1, 2 * k)), (k, mult)
        # the point q_v = 1/k, alpha = beta = (k+1)/(2k) meets every inequality used, with value 4 + 1/k
        if k <= 8:
            for mask in range(1, 1 << (2 * k - 1)):
                if mask & (mask >> 1):
                    continue
                c = {v + 1 for v in range(2 * k - 1) if mask >> v & 1}
                qc = Fraction(len(c), k)
                assert qc <= 1
                if 2 * k - 1 not in c:
                    assert Fraction(k + 1, 2 * k) + qc / 2 <= 1
                if 1 not in c:
                    assert Fraction(k + 1, 2 * k) + qc / 2 <= 1
            assert Fraction(2 * k - 1, k) + 4 * Fraction(k + 1, 2 * k) == 4 + Fraction(1, k)
    print(f"families C1, C2 independent, avoiding the end neighbours, multiplicities k-1 (odd positions) and k (even) "
          f"for k = 2..{args.kmax}; the uniform point meets every inequality for k <= 8 (value 4 + 1/k)", flush=True)
    # (2) the inequalities on random rules
    rng = random.Random(args.seed)
    for n in args.n:
        k = n // 2
        adj, full = cycle_adj(n), (1 << n) - 1
        em = [(1 << j) | (1 << (j + 1) % n) for j in range(n)]
        C1, C2 = sepfrac_families(k)
        pats, worst = 0, Fraction(0)
        for r in range(2 * args.rules):
            order, vord = list(range(n)), list(range(n))
            if r < args.rules:
                rng.shuffle(order)
                rng.shuffle(vord)
            else:
                a = generic_a(adj, rng)
                order = sorted(range(n), key=lambda j: -(a[j] + a[(j + 1) % n]))
                vord = sorted(range(n), key=lambda v: -a[v])
            f = rule_from_orders(adj, edge_list(n, order), vord)
            g = rule_from_orders(adj, edge_list(n, order[1:]), vord)
            pv = pivots(n, f)
            u, w = order[0], (order[0] + 1) % n
            e1 = em[order[0]]
            p = [(w + i) % n for i in range(n)]  # path positions: p[0] = w, p[2k] = u
            msk = lambda c: sum(1 << p[i] for i in c)  # noqa: E731
            B = msk(range(1, 2 * k, 2))
            Aint = msk(range(2, 2 * k - 1, 2))
            ends = msk([1, 2 * k - 1])
            M1 = [msk(c) | (1 << u) for c in C1]  # independent in C_n: u plus a set avoiding p_{2k-1} and w
            M2 = [msk(c) | (1 << w) for c in C2]
            for I in range(1 << n):
                if I & e1:
                    continue
                D = full & ~I
                al = be = sq = sB = tot = 0
                sM1, sM2, sC1, sC2 = [0] * k, [0] * k, [0] * k, [0] * k
                S = D
                while True:
                    T = D & ~S
                    X, Xp = I | S, I | T
                    K = pv[X] & pv[Xp]
                    tot += PC[K]
                    for j in range(k):  # Lemma C on all splits
                        sM1[j] += PC[K & M1[j]]
                        sM2[j] += PC[K & M2[j]]
                    if not ((S & e1) == e1 or (T & e1) == e1):
                        Xu, Xw = (X, Xp) if S >> u & 1 else (Xp, X)
                        a_, b_ = g[Xu] >> u & 1, g[Xw] >> w & 1
                        assert a_ == K >> u & 1 and b_ == K >> w & 1, (n, order, vord, I, S)
                        al += a_
                        be += b_
                        sq += PC[K & ~e1]
                        sB += PC[K & B]
                        for j in range(k):
                            sC1[j] += PC[K & M1[j] & ~e1]
                            sC2[j] += PC[K & M2[j] & ~e1]
                        assert a_ + b_ + PC[K & Aint] <= 2, (n, order, vord, I, S)  # pointwise, section 7
                        if a_ and b_:
                            assert K & ~e1 & ~ends == 0, (n, order, vord, I, S)
                    if S == 0:
                        break
                    S = (S - 1) & D
                half = 1 << (PC[D] - 1)  # number of separating splits
                assert sB <= half  # Lemma C on the separating splits, C = B
                assert all(x <= 2 * half for x in sM1 + sM2)  # Lemma C on all splits
                # all-split sums in separating terms: [u in K] counts twice (Lemma M), v off e_1 once
                assert all(sM1[j] == 2 * al + sC1[j] and sM2[j] == 2 * be + sC2[j] for j in range(k))
                sA = sq - sB
                assert sum(sM1) + sum(sM2) == 2 * k * (al + be) + (k - 1) * sB + k * sA  # the multiplicities
                Q = sq + 2 * al + 2 * be
                assert Q == tot  # Lemma M (c)
                assert k * Q <= 4 * k * half + sB <= (4 * k + 1) * half, (n, order, vord, I)
                worst = max(worst, Fraction(Q, half))
                pats += 1
        print(f"C_{n}: {args.rules} abstract + {args.rules} maximum-a rules, {pats} (rule, I) with I missing e_1: "
              f"Lemma C on B over the separating splits, Lemma C on u + C1[j] and w + C2[j] over all splits, "
              f"a + b + |K & A_int| <= 2 and (a = b = 1 => K - e_1 inside the end neighbours) split by split; "
              f"largest separating average of |K| + |K & e_1|: {worst} (bound 4 + 1/{k})", flush=True)
    print("sepfrac: OK")
    return 0


def tail_check_pattern(n, order, em, pv, I, VF, F, x, stats):
    """S7.md section 8 at one pattern I and one uncovered vertex x: every finite step of the proof, split by split."""
    full = (1 << n) - 1
    D = full & ~I
    nd = D.bit_count()
    Ks = {}
    S = D
    while True:
        Ks[S] = pv[I | S] & pv[I | (D & ~S)]
        if S == 0:
            break
        S = (S - 1) & D
    xb = 1 << x
    xK = 0
    for S, K in Ks.items():
        T = D & ~S
        if K & xb:
            xK += 1
            for e in F:  # x in K forces every edge of F to separate
                assert e & S and e & T, (n, order, I, S, x)
    if I & VF:
        assert xK == 0, (n, order, I, x)  # I meets V(F): x is never in K
        stats["meet"] += 1
        return
    assert xK << (len(F)) <= 1 << nd, (n, order, I, x)  # P(x in K) <= 2^-(r-1)
    stats["hard"] += 1
    # path C_n - x coloured from x+1; B is the other class
    cls = [0] * n
    for i in range(1, n):
        cls[(x + i) % n] = i & 1
    e1, e2 = em[order[0]], em[order[1]]
    for u in range(n):
        if not (e1 >> u & 1) or e2 >> u & 1:
            continue  # u in e_1 - e_2
        A = sum(1 << v for v in range(n) if v != x and cls[v] == cls[u])
        B = full & ~A & ~xb
        assert all(not (A & em[j]) or (A & em[j]).bit_count() == 1 for j in range(n) if not (em[j] & xb)), "A independent"
        w = (e1 & ~(1 << u)).bit_length() - 1
        d = (u - 1) % n if (u + 1) % n == w else (u + 1) % n
        assert cls[w] != cls[u] and d != w
        U = e1 | e2
        # Lemma C for A: |K & A| <= 2; the swap S -> S - s + t sends 2-splits injectively into 0-splits
        sumA = sumB = sumK = zeros = twos = 0
        image = set()
        for S, K in Ks.items():
            KA = K & A
            c = KA.bit_count()
            assert c <= 2, (n, order, I, S)
            sumA += c
            sumB += (K & B).bit_count()
            sumK += K.bit_count()
            if c == 0:
                zeros += 1
            elif c == 2:
                twos += 1
                s, t = KA & S, KA & ~S
                assert s and t, (n, order, I, S)
                S2 = (S & ~s) | t
                assert Ks[S2] & A == 0 and S2 not in image, (n, order, I, S)
                image.add(S2)
        assert sumA == (1 << nd) - zeros + twos and sumB <= 1 << nd, (n, order, I)
        # the event of the proof and its mirror
        if not (I >> d & 1):
            Xfix = U | (1 << d)
            g = next(j for j in range(n) if not (em[j] & Xfix))  # an edge missing the <= 5 fixed vertices
            stats["case_d_free"] += 1
        else:
            Xfix = U
            g = next(j for j in order[:len(F)] if not (em[j] & U))  # an edge of F missing U (|F| >= 6)
            assert em[u if (u + 1) % n == d else (u - 1) % n] == (1 << u) | (1 << d) and (1 << u) | (1 << d) not in F  # ud is not in F
            stats["case_d_in_I"] += 1
        Yfix = em[g] & D
        assert Xfix & I == 0 and Xfix & Yfix == 0 and (Xfix | Yfix).bit_count() <= 7, (n, order, I)
        ev = 0
        for S, K in Ks.items():
            T = D & ~S
            for P, Q in ((S, T), (T, S)):  # P = coins of the copy holding U, Q = the other copy's
                if P & Xfix == Xfix and Q & Yfix == Yfix:
                    ev += 1
                    assert pv[I | P] == e1 and not (pv[I | Q] >> u & 1), (n, order, I, S)
                    assert K & A == 0 and S not in image, (n, order, I, S)  # an unmatched zero
        assert ev << 6 >= 1 << nd, (n, order, I, ev)  # probability >= 1/64
        assert sumA << 6 <= 63 << nd and sumK == sumA + sumB + xK, (n, order, I)  # V = A + B + x
        assert sumK <= 2 << nd, (n, order, I)
        stats["worst"] = max(stats["worst"], Fraction(sumK, 1 << nd))
        stats["worstA"] = max(stats["worstA"], Fraction(sumA, 1 << nd))


def cmd_tail(args):
    """S7.md section 8 (cx-north-wren's proof for n >= 13): every finite step, on random rules of C_13 and C_15."""
    rng = random.Random(args.seed)
    for n in args.n:
        k = (n - 1) // 2
        adj, full = cycle_adj(n), (1 << n) - 1
        em = [(1 << j) | (1 << (j + 1) % n) for j in range(n)]
        stats = {"hard": 0, "meet": 0, "case_d_free": 0, "case_d_in_I": 0, "worst": Fraction(0), "worstA": Fraction(0)}
        rs = []
        for r in range(2 * args.rules):
            order, vord = list(range(n)), list(range(n))
            if r < args.rules:
                rng.shuffle(order)
                rng.shuffle(vord)
                if r % 2:  # exercise the case d in I: e_1 = {m+1, m+2}, both edges at m listed last
                    m = rng.randrange(n)
                    mid = [j for j in range(n) if j not in ((m + 1) % n, (m - 1) % n, m)]
                    rng.shuffle(mid)
                    order = [(m + 1) % n] + mid + [(m - 1) % n, m]
            else:
                a = generic_a(adj, rng)
                order = sorted(range(n), key=lambda j: -(a[j] + a[(j + 1) % n]))
                vord = sorted(range(n), key=lambda v: -a[v])
            f = rule_from_orders(adj, edge_list(n, order), vord)
            pv = pivots(n, f)
            cov, rr = 0, 0
            while cov != full:
                cov |= em[order[rr]]
                rr += 1
            F = [em[j] for j in order[:rr - 1]]
            VF = 0
            for e in F:
                VF |= e
            missed = full & ~VF
            assert rr - 1 >= k and missed and missed & ~em[order[rr - 1]] == 0, (n, order)
            rs.append(rr - 1)
            hard = [I for I in range(1 << n) if I & ~missed == 0]  # every I missing V(F)
            meet = [rng.randrange(1, 1 << n) | (1 << rng.choice([v for v in range(n) if VF >> v & 1]))
                    for _ in range(args.meet)]
            for x in range(n):
                if missed >> x & 1:
                    for I in hard + meet:
                        tail_check_pattern(n, order, em, pv, I, VF, F, x, stats)
        print(f"C_{n}: {args.rules} abstract + {args.rules} maximum-a rules; r - 1 = |F| ranges over {min(rs)}..{max(rs)} "
              f"(>= k = {k}); {stats['meet']} (I, x) with I meeting V(F): x never in K; {stats['hard']} (I, x) with I "
              f"missing V(F): x in K only when F separates, P(x in K) <= 2^-|F|, Lemma C swap for A injective into "
              f"zeros, event + mirror (d free: {stats['case_d_free']}, d in I: {stats['case_d_in_I']} (I, x, u)) "
              f"has probability >= 1/64 and only unmatched zeros, so average |K & A| <= 63/64 "
              f"(largest {stats['worstA']}); largest split average of |K| there: {stats['worst']}", flush=True)
    print("tail: OK")
    return 0


def sample_draws(n, count, seed, second):
    """Replay s7_exhaust.c's sampling mode: splitmix64 Fisher-Yates on positions after edge 0 (and SECOND)."""
    mask, state, out = (1 << 64) - 1, seed, []
    first = 2 if second > 0 else 1
    for _ in range(count):
        perm = [0] + ([second] if second > 0 else []) + [j for j in range(1, n) if j != second]
        for i in range(n - 1, first, -1):
            state = (state + 0x9E3779B97F4A7C15) & mask
            z = state
            z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & mask
            z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & mask
            z ^= z >> 31
            r = first + z % (i - first + 1)
            perm[i], perm[r] = perm[r], perm[i]
        out.append(tuple(perm))
    return out


def cmd_draws(args):
    """Count the edge lists behind logs/s7_sample_13_15_17.log and check each logged witness is one of its run's draws."""
    runs, worst = [], []
    with open(args.log) as fh:
        for line in fh:
            if line.startswith("$"):
                for cmd in line[1:].split(";"):
                    w = cmd.split()
                    if len(w) >= 5 and w[0] == "s7_exhaust" and w[2] == "r":
                        runs.append((int(w[1]), int(w[3]), int(w[4]), int(w[5]) if len(w) > 5 else 0))
            elif line.startswith("worst order:"):
                worst.append(tuple(map(int, line.split("I =")[0].split(":")[1].split())))
    assert runs and len(runs) == len(worst), (len(runs), len(worst))
    total = distinct = 0
    for n in sorted({r[0] for r in runs}):
        seen = []
        for (m, count, seed, second), w in zip(runs, worst):
            if m == n:
                d = sample_draws(n, count, seed, second)
                assert len(d) == count and all(sorted(p) == list(range(n)) and p[0] == 0 for p in d)
                assert second == 0 or all(p[1] == second for p in d)
                assert w in d, (n, seed, w)
                seen += d
        total, distinct = total + len(seen), distinct + len(set(seen))
        print(f"C_{n}: {len(seen)} draws, {len(set(seen))} distinct edge lists; logged witnesses found among their run's draws")
    print(f"all: {len(runs)} runs, {total} draws, {distinct} distinct edge lists")
    print("draws: OK")
    return 0


def main():
    if not __debug__:
        raise SystemExit("run without -O: the checks use assert")
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("c5")
    sub.add_parser("bound")
    sub.add_parser("sep")
    p = sub.add_parser("phases")
    p.add_argument("--seed", type=int, default=1)
    p = sub.add_parser("xcheck")
    p.add_argument("--n", type=int, nargs="+", default=[5, 7, 9])
    p.add_argument("--rules", type=int, default=100)
    p.add_argument("--seed", type=int, default=1)
    p.add_argument("--exe", default=os.path.join(HERE, "s7_exhaust"))
    p = sub.add_parser("lemmad")
    p.add_argument("--n", type=int, nargs="+", default=[5, 7, 9])
    p.add_argument("--rules", type=int, default=100)
    p.add_argument("--seed", type=int, default=1)
    p = sub.add_parser("losing")
    p.add_argument("--n", type=int, nargs="+", default=[5, 7, 9])
    p.add_argument("--rules", type=int, default=100)
    p.add_argument("--seed", type=int, default=1)
    p = sub.add_parser("frac")
    p.add_argument("--n", type=int, nargs="+", default=[7, 9, 11])
    p.add_argument("--rules", type=int, default=20)
    p.add_argument("--seed", type=int, default=1)
    p = sub.add_parser("monosep")
    p.add_argument("--n", type=int, nargs="+", default=[5, 7, 9])
    p.add_argument("--rules", type=int, default=50)
    p.add_argument("--seed", type=int, default=1)
    p = sub.add_parser("sepfrac")
    p.add_argument("--n", type=int, nargs="+", default=[5, 7, 9])
    p.add_argument("--rules", type=int, default=50)
    p.add_argument("--seed", type=int, default=1)
    p.add_argument("--kmax", type=int, default=60)
    p = sub.add_parser("tail")
    p.add_argument("--n", type=int, nargs="+", default=[13])
    p.add_argument("--rules", type=int, default=20)
    p.add_argument("--meet", type=int, default=2)
    p.add_argument("--seed", type=int, default=1)
    p = sub.add_parser("draws")
    p.add_argument("--log", default=os.path.join(HERE, "logs", "s7_sample_13_15_17.log"))
    args = ap.parse_args()
    if args.cmd == "tail" and (args.rules < 1 or args.meet < 0 or any(not (13 <= n <= 17 and n % 2) for n in args.n)):
        ap.error("need --rules >= 1, --meet >= 0 and odd n in 13..17")
    if args.cmd in ("frac", "lemmad", "losing", "monosep", "sepfrac") and (args.rules < 1 or any(not (5 <= n <= 11 and n % 2) for n in args.n)):
        ap.error("need --rules >= 1 and odd n in 5..11")
    if args.cmd == "xcheck" and (args.rules < 1 or any(not (5 <= n <= 11 and n % 2) for n in args.n)):
        ap.error("need --rules >= 1 and odd n in 5..11")
    return {"c5": cmd_c5, "bound": cmd_bound, "xcheck": cmd_xcheck, "sep": cmd_sep, "phases": cmd_phases,
            "frac": cmd_frac, "lemmad": cmd_lemmad,
            "losing": cmd_losing, "monosep": cmd_monosep, "sepfrac": cmd_sepfrac, "tail": cmd_tail,
            "draws": cmd_draws}[args.cmd](args)


if __name__ == "__main__":
    sys.exit(main())

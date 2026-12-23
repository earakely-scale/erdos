"""One-mark deletion repair of a 4-mark Bose-Chowla image (REACHDENSE3 §3.3 / §4 item 3), REACHDENSE7.

Usage (from experiments/erdos530/upper-terminal-hperfect): python3 -B bose_repair.py q A B c v Bfile
Image I = c*B + v mod N (N = q^2-1), each residue lifted to itself in [1, N] (0 -> N); Sidon in Z
(REACHDENSE2 Lemma 2). For each mark y outside the image, adding y creates the Sidon conflicts
    y + s = s1 + s2   (s, s1, s2 in I; s1 = s2 allowed)     and     2y = s1 + s2   (s1, s2 in I),
and one non-mark element of each conflict must be deleted. All conflicts are found exactly with field
arithmetic: write t^(u(x-v)) = t + beta(x) for x in I (u = c^-1), Z = t^(u(y-v)). Then y+s = s1+s2 (mod N)
iff Z(t+beta) = (t+a1)(t+a2), a quadratic in (a1, a2) with sum/product linear in beta; each mod-N
solution is kept only if it holds in Z. This is cross-checked against a direct O(q) test on a sample.
Prints, per y: conflicts, a disjoint-conflict packing (lower bound on deletions) and a greedy hitting set
(upper bound), against the slack q - ceil(4m/5) - (core-site hits).
"""
import sys
from math import gcd

import numpy as np

sys.path.insert(0, ".")
import reachmob  # noqa: E402

if not __debug__:
    raise RuntimeError("run with assertions enabled")


def main():
    q, A, Bc, c, v = (int(a) for a in sys.argv[1:6])
    Bset = np.array([int(s) for s in open(sys.argv[6])], dtype=np.int64)
    _, I8, X, _, ell, _ = reachmob.make_row(3, True)
    m, M = ell**4, ell**8
    need = -(-4 * m // 5)
    marks = sorted(I8)
    N = q * q - 1
    assert len(Bset) == q and gcd(c, N) == 1 and N <= M
    u = pow(c, -1, N)

    # beta(b) for every b in B: t^b = beta + 1*t, vectorised square-and-multiply in F_q[t]/(t^2 - A t - Bc).
    def vmul(x0, x1, y0, y1):
        c0, c1, c2 = x0 * y0 % q, (x0 * y1 + x1 * y0) % q, x1 * y1 % q
        return (c0 + c2 * Bc) % q, (c1 + c2 * A) % q

    def pw(x, e):  # scalar
        r = (1, 0)
        while e:
            if e & 1:
                r = vmul(r[0], r[1], x[0], x[1])
            x = vmul(x[0], x[1], x[0], x[1])
            e >>= 1
        return r

    r0, r1 = np.ones(q, np.int64), np.zeros(q, np.int64)
    b0, b1 = np.zeros(q, np.int64), np.ones(q, np.int64)
    e = Bset.copy()
    while e.any():
        odd = (e & 1).astype(bool)
        n0, n1 = vmul(r0, r1, b0, b1)
        r0, r1 = np.where(odd, n0, r0), np.where(odd, n1, r1)
        b0, b1 = vmul(b0, b1, b0, b1)
        e >>= 1
    assert (r1 == 1).all(), "Bfile element not in t + F_q"
    beta = r0
    assert len(set(beta.tolist())) == q
    b_of_beta = np.empty(q, np.int64)
    b_of_beta[beta] = Bset
    lift_of = lambda b: np.array([(c * int(x) + v) % N or N for x in b], np.int64)  # exact Python ints  # noqa: E731
    Xl = lift_of(Bset)  # lifts, indexed like Bset
    x_of_beta = lift_of(b_of_beta)  # lift of the element with given beta
    Iset = set(Xl.tolist())
    assert len(Iset) == q and max(Iset) <= N
    inside = [y for y in marks if y in Iset]
    outside = [y for y in marks if y not in Iset]
    Xhits = sorted(set(X) & Iset)
    slack = q - need - len(Xhits)
    print(f"q={q} c={c} v={v}: |I|={q}, marks inside {inside}; core-site hits {len(Xhits)}; "
          f"ceil(4m/5)={need}; deletion slack for one extra mark = q+1-1-ceil(4m/5)-hits = {slack} "
          f"({slack / m:.4f} m)")
    sq = np.full(q, -1, np.int64)
    sq[(np.arange(q, dtype=np.int64) ** 2) % q] = np.arange(q, dtype=np.int64)
    inv2 = pow(2, -1, q)
    protected = set(inside)
    res = {}
    for y in outside:
        w = u * (y - v) % N
        P0, P1 = pw((0, 1), w)
        conf = set()

        def solve(sig, pi):
            disc = (sig * sig - 4 * pi) % q
            r = sq[disc]
            ok = r >= 0
            a1 = (sig + r) * inv2 % q
            a2 = (sig - r) * inv2 % q
            return ok, a1, a2

        # y + s = s1 + s2 for s = x_of_beta[beta], all beta at once
        bet = np.arange(q, dtype=np.int64)
        sig = (P1 + P0 + bet * P1 - 1) % q
        pi = (19 * P1 + bet * P0 - 19) % q if Bc == 19 and A == 1 else None
        assert pi is not None, "formula written for t^2 = t + 19"
        ok, a1, a2 = solve(sig, pi)
        s = x_of_beta
        s1, s2 = x_of_beta[a1], x_of_beta[a2]
        hit = ok & (y + s == s1 + s2)
        for i in np.flatnonzero(hit):
            conf.add(tuple(sorted({int(s[i]), int(s1[i]), int(s2[i])})))
        n1 = int(hit.sum())
        # 2y = s1 + s2: Z^2 = (t+a1)(t+a2)
        Q0, Q1 = vmul(P0, P1, P0, P1)
        sg, pp = (Q1 - 1) % q, (Q0 - 19) % q
        disc = (sg * sg - 4 * pp) % q
        n2 = 0
        if sq[disc] >= 0:
            r = int(sq[disc])
            x1, x2 = int(x_of_beta[(sg + r) * inv2 % q]), int(x_of_beta[(sg - r) * inv2 % q])
            if x1 + x2 == 2 * y:
                conf.add(tuple(sorted({x1, x2})))
                n2 = 1
        # cross-check on a sample of s: direct search s1 in I with y + s - s1 in I
        rng = np.random.default_rng(7)
        Iarr = np.array(sorted(Iset), np.int64)
        for i in rng.choice(q, 40, replace=False):
            si = int(s[i])
            t = y + si - Iarr
            direct = {tuple(sorted({si, int(a), int(b)})) for a, b in zip(Iarr, t) if int(b) in Iset}
            dset = {d for d in direct if d}
            assert all(d in conf for d in dset), (si, dset)
        for cc in conf:
            assert not set(cc) <= protected, f"conflict among marks only {cc}"
        conf = sorted(conf, key=len)
        # lower bound: disjoint packing (non-mark elements; X-hit deletions do not count against it)
        used, pack = set(), 0
        Xs = set(Xhits)
        for cc in conf:
            cand = set(cc) - protected
            if cand & Xs:
                continue  # already removed for the core sites
            if not used & cand:
                used |= cand
                pack += 1
        # greedy hitting set
        from collections import Counter
        freq = Counter(x for cc in conf for x in cc)
        removed = set(Xs)
        for cc in conf:
            if removed & set(cc):
                continue
            removed.add(max(set(cc) - protected, key=lambda x: freq[x]))
        greedy = len(removed) - len(Xs)
        size = q - len(removed) + 1
        res[y] = (len(conf), pack, greedy)
        print(f"  add y={y}: conflicts {len(conf)} (y+s=s1+s2: {n1}, 2y=s1+s2: {n2}); disjoint packing "
              f"{pack} = {pack / m:.4f} m; greedy deletions {greedy}; slack {slack}; "
              f"greedy |I| = {size} ({size / m:.4f} m) vs {need}: 5 marks by deletion "
              f"{'POSSIBLE (greedy works)' if greedy <= slack else ('IMPOSSIBLE (packing > slack)' if pack > slack else 'undecided')}")
    return res


if __name__ == "__main__":
    main()

"""Lift-or-delete (re-lifting) repair of the 9 four-mark Bose images at q = 388961 (REACHDENSE15, P9ar part 2).

Usage (from experiments/erdos530/upper-terminal-hperfect):  python3 -B relift15.py Bfile
Bfile = the q discrete logs of t + F_q (dumped by `./bosescan 388961 1 3 0 0 <marks> Bfile`).

Image I = c*B + v mod N, N = q^2 - 1 < M = 26^8. A residue r in [1, N] (0 -> N) has the lifts r and, if
r + N <= M, also r + N ("double"); otherwise it is "single". Any choice of ONE lift per kept residue is Sidon
in Z (a+b = c+d in Z forces the same residue multisets, and each residue has one lift). The 4 marks in the
image keep their own lift (eps = 0). A double residue whose upper lift r + N is a core site of X is treated
as single (lifting it there means deleting it). For the extra mark y every MOD-N conflict is listed exactly
(field arithmetic as in bose_repair.py):
    y + s = s1 + s2 :  y + r_s - r_s1 - r_s2 = N * t0  and the conflict holds in Z iff eps_s1 + eps_s2 - eps_s = t0
    2y = s1 + s2    :  2y - r_s1 - r_s2 = N * t0       and it holds iff eps_s1 + eps_s2 = t0
Lower bound on deletions [paper proof, REACHDENSE4 §1 levels 1-2]:
  level 1: a conflict with no free (double, non-mark, non-X) element that holds at eps = 0 must lose an element;
  level 2: for a free k, a conflict T0 whose only free element is k and holds at eps_k = 0, and T1 holding at
           eps_k = 1, force a deletion in T0 u T1.
A greedy family of pairwise disjoint such sets (deletable = non-mark elements) is a lower bound on the
deletions of ANY lift-or-delete repair holding the 4 image marks and y. Slack = q + 1 - ceil(4m/5) - hits.
"""
import sys
from collections import defaultdict
from math import gcd

import numpy as np

sys.path.insert(0, ".")
import reachmob  # noqa: E402

if not __debug__:
    raise RuntimeError("run with assertions enabled")

Q = 388961
# The 9 distinct 4-mark images (REACHDENSE14 §3), one (c, v) of each Frobenius pair.
IMAGES = [
    (16776851393, 26100155733), (24584372473, 4733980929), (48869017019, 40155972358),
    (58911964219, 40155972358), (36192295189, 63248520137), (11121356023, 32968167590),
    (138469713937, 47994339049), (924726107, 28213288494), (63144248711, 84110235742),
]


def vmul(x0, x1, y0, y1, q, A=1, Bc=19):
    c0, c1, c2 = x0 * y0 % q, (x0 * y1 + x1 * y0) % q, x1 * y1 % q
    return (c0 + c2 * Bc) % q, (c1 + c2 * A) % q


def pw(x, e, q):
    r = (1, 0)
    while e:
        if e & 1:
            r = vmul(r[0], r[1], x[0], x[1], q)
        x = vmul(x[0], x[1], x[0], x[1], q)
        e >>= 1
    return r


def betas(Bset, q):
    r0, r1 = np.ones(q, np.int64), np.zeros(q, np.int64)
    b0, b1 = np.zeros(q, np.int64), np.ones(q, np.int64)
    e = Bset.copy()
    while e.any():
        odd = (e & 1).astype(bool)
        n0, n1 = vmul(r0, r1, b0, b1, q)
        r0, r1 = np.where(odd, n0, r0), np.where(odd, n1, r1)
        b0, b1 = vmul(b0, b1, b0, b1, q)
        e >>= 1
    assert (r1 == 1).all(), "Bfile element not in t + F_q"
    assert len(set(r0.tolist())) == q
    return r0


def packing(sets):
    used, pack = set(), 0
    for s in sorted(sets, key=len):
        if not used & s:
            used |= s
            pack += 1
    return pack


def run_image(c, v, Bset, beta, marks, X, M, need, q, hook=None, only=None):
    N = q * q - 1
    assert gcd(c, N) == 1 and N <= M
    u = pow(c, -1, N)
    b_of_beta = np.empty(q, np.int64)
    b_of_beta[beta] = Bset
    x_of_beta = np.array([(c * int(b) + v) % N or N for b in b_of_beta], np.int64)
    Iset = set(x_of_beta.tolist())
    assert len(Iset) == q and max(Iset) <= N
    inside = [y for y in marks if y in Iset]
    outside = [y for y in marks if y not in Iset]
    assert len(inside) == 4
    Xs = set(X)
    hits = len(Xs & Iset)
    slack = q + 1 - need - hits
    prot = set(inside)
    free = (x_of_beta + N <= M)
    xb = x_of_beta.tolist()
    for i, x in enumerate(xb):
        if x in prot or (x + N) in Xs:
            free[i] = False
    nX = sum(1 for x in xb if x + N <= M and (x + N) in Xs and x not in prot)
    print(f"image c={c} v={v}: marks {[marks.index(y) for y in inside]}; core-site hits {hits}; "
          f"double residues {int((x_of_beta + N <= M).sum())} ({(x_of_beta + N <= M).mean():.4f}), "
          f"of them upper lift in X {nX}, free {int(free.sum())}; slack q+1-ceil(4m/5)-hits = {slack}")
    sq = np.full(q, -1, np.int64)
    sq[(np.arange(q, dtype=np.int64) ** 2) % q] = np.arange(q, dtype=np.int64)
    inv2 = pow(2, -1, q)
    out = {}
    for y in outside:
        if only is not None and y != only:
            continue
        w = u * (y - v) % N
        P0, P1 = pw((0, 1), w, q)
        bet = np.arange(q, dtype=np.int64)
        sig = (P1 + P0 + bet * P1 - 1) % q
        pi = (19 * P1 + bet * P0 - 19) % q
        disc = (sig * sig - 4 * pi) % q
        r = sq[disc]
        ok = r >= 0
        a1 = (sig + r) * inv2 % q
        a2 = (sig - r) * inv2 % q
        idx = np.flatnonzero(ok)
        i0, i1, i2 = idx, a1[idx], a2[idx]
        s, s1, s2 = x_of_beta[i0], x_of_beta[i1], x_of_beta[i2]
        D = y + s - s1 - s2
        assert (D % N == 0).all()
        t0 = D // N
        assert ((i0 != i1) & (i0 != i2)).all()
        # (indices, coefficients, t0): conflict holds iff sum coef*eps = t0
        cons = []
        for j in range(len(idx)):
            a, b, cc, t = int(i0[j]), int(i1[j]), int(i2[j]), int(t0[j])
            coef = defaultdict(int)
            coef[a] -= 1
            coef[b] += 1
            coef[cc] += 1
            cons.append((coef, t))
        Q0, Q1 = vmul(P0, P1, P0, P1, q)
        sg, pp = (Q1 - 1) % q, (Q0 - 19) % q
        dd = (sg * sg - 4 * pp) % q
        nB = 0
        if sq[dd] >= 0:
            rr = int(sq[dd])
            b1, b2 = (sg + rr) * inv2 % q, (sg - rr) * inv2 % q
            DD = 2 * y - xb[b1] - xb[b2]
            assert DD % N == 0 and b1 != b2
            coef = defaultdict(int)
            coef[b1] += 1
            coef[b2] += 1
            cons.append((coef, DD // N))
            nB = 1
        # sampled direct cross-check of completeness mod N (40 s): y + s - s1 in I (mod N)
        rng = np.random.default_rng(7)
        Ires = np.array(xb, np.int64) % N
        pos = {int(x): j for j, x in enumerate(Ires)}
        found = defaultdict(set)
        for coef, t in cons:
            neg = [k for k, cf in coef.items() if cf < 0]
            if neg:
                found[neg[0]].add(frozenset(k for k, cf in coef.items() if cf > 0))
        for i in rng.choice(q, 40, replace=False):
            tt = (y + xb[i] - Ires) % N
            hit = np.flatnonzero(np.isin(tt, Ires))
            direct = {frozenset((int(j), pos[int(tt[j])])) for j in hit}
            assert len(direct) <= 1 and direct <= found[int(i)], (i, direct, found[int(i)])
        if hook is not None:
            hook(y, cons, free, xb, prot, slack)
        tdist = defaultdict(int)
        lvl1, h0, h1, nfree0 = [], defaultdict(list), defaultdict(list), 0
        for coef, t in cons:
            tdist[t] += 1
            fr = [k for k in coef if free[k]]
            dele = frozenset(k for k in coef if xb[k] not in prot)
            if not fr:
                if t == 0:
                    assert dele, "conflict among marks and y only"
                    lvl1.append(dele)
            elif len(fr) == 1:
                k = fr[0]
                cf = coef[k]
                for e in (0, 1):
                    if cf * e == t:
                        (h0 if e == 0 else h1)[k].append(dele)
        # level 2: per free k, pair up disjoint-as-possible T0, T1 (greedy: zip the lists)
        lvl2 = []
        for k in set(h0) & set(h1):
            for T0, T1 in zip(h0[k], h1[k]):
                lvl2.append(T0 | T1)
        p1 = packing(lvl1)
        p12 = packing(lvl1 + lvl2)
        verdict = "IMPOSSIBLE (packing > slack)" if p12 > slack else "undecided"
        print(f"  add y{marks.index(y)}={y}: mod-N conflicts {len(cons)} (2y: {nB}); t0 counts "
              f"{dict(sorted(tdist.items()))}; level-1 forced {len(lvl1)}, packing {p1}; level-2 sets "
              f"{len(lvl2)}; packing(level 1+2) {p12} = {p12 / slack:.2f} x slack -> 5 marks by re-lifting "
              f"{verdict}")
        out[y] = (p12, slack)
    return out


def main():
    Bset = np.array([int(s) for s in open(sys.argv[1])], dtype=np.int64)
    q = Q
    assert len(Bset) == q
    _, I8, X, _, ell, _ = reachmob.make_row(3, True)
    m, M = ell**4, ell**8
    need = -(-4 * m // 5)
    marks = sorted(I8)
    print(f"q={q} N={q*q-1} M={M} M-N={M-(q*q-1)} m={m} ceil(4m/5)={need} |X|={len(X)}")
    beta = betas(Bset, q)
    sel = [int(a) for a in sys.argv[2:]] or range(len(IMAGES))
    worst = None
    for i in sel:
        c, v = IMAGES[i]
        res = run_image(c, v, Bset, beta, marks, X, M, need, q)
        for y, (p, sl) in res.items():
            worst = min(worst or 1e9, p / sl)
    print(f"min packing/slack over the runs: {worst:.3f}")


if __name__ == "__main__":
    main()

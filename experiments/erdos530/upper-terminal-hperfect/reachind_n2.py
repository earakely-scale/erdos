"""REACHIND_N2 (Erdos #530, BOUND P5o, t-ad0b75f466): a base condition that kills every (N2) relation of REACHIND8.

REACHIND_N2.md proves, for recorded sites f_i = -iA - b^i (+ t_i), g_i = -f_i + s_i (sum) or f_i + d_i (length):
  Lemma 1: every (N2) relation of REACHIND8 section 1 is a Sidon violation f_i + y = g_i + w or f_i + g_i = y + w
           of the recorded set I; so if I is Sidon (both builders assert it) no (N2) relation holds, on every core.
  Lemma 2: every (N2) relation has |D| >= b(b-1)^2, where D = phi(p) -/+ phi(q) -/+ 2b^i, phi(p) = sgn(p) b^|p|,
           while its label side has |RHS| <= 2M (labels in [1, M], no shift).  So b(b-1)^2 > 2M kills (N2).
This script:
  1. checks Lemma 2's bound min|D| = b(b-1)^2 (K >= 3) by enumerating every admissible (i, p, q), b = 2..40, K = 3..9;
  2. lists (N2) relations by its own generalised formula (any base b, shift t) and checks it equals
     reachind8.patterns' label-only relations at b = 7, t = 0, on the INDUCED_TERM rows and the sharpness list;
  3. checks Lemma 1 both ways: (N2) relations == the Sidon violations of I through a whole rec pair (A0 = 10^12);
  4. base 7: (N2) on INDUCED_B, INDUCED5 and all 45 INDUCED_B sweep cores F(a, b'), odd 5 <= a <= b' <= 21;
     the size condition 252 > 2M and the smallest base meeting b(b-1)^2 > 2M;
  5. sweeps bases b = 2..16 on every one of these label lists (count of (N2) relations);
  6. sharpness: the label list c1 = length 126, c2 = sum 127, c3 = sum 1 (2M = 254 = 252 + 2) has an (N2) relation at
     b = 7, replayed by reachind8.patterns unchanged.
Run (from this directory):  python3 -B reachind_n2.py > reachind_n2.log
Imports reachind8, induced_term, induced_b unchanged.  Deterministic; timings on stderr.
"""
import sys
import time
from itertools import combinations_with_replacement, product
from pathlib import Path

if not __debug__:
    raise RuntimeError("run with assertions enabled")
HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "upper-marginal-sharp" / "terminal")]
import induced_term as it
import induced_b
from reachind8 import patterns


def phi(p, b):
    return b ** p if p > 0 else -(b ** -p)


def min_D(b, K):
    """min |D| over every admissible (N2) coefficient pattern (REACHIND_N2.md section 2) with K labels."""
    best = None
    for i in range(1, K + 1):
        for p, q in product([x for x in range(-K, K + 1) if x and abs(x) != i], repeat=2):
            if p - q == 2 * i:                       # sum c_i
                D = phi(p, b) - phi(q, b) - 2 * b ** i
            elif p + q == -2 * i:                    # length c_i
                D = phi(p, b) + phi(q, b) + 2 * b ** i
            else:
                continue
            assert D != 0
            best = abs(D) if best is None else min(best, abs(D))
    return best


def sites(labels, b, t=None, A=None):
    """Recorded sites (index, name, kappa, rho) for base b and shift t_i (A=None) or their values at scale A."""
    t = t or [0] * len(labels)
    out = []
    for i, (kind, v) in enumerate(labels, 1):
        rf = -b ** i + t[i - 1]
        rg = -rf + v if kind == "R" else rf + v
        kg = i if kind == "R" else -i
        out.append((i, "f", -i, rf))
        out.append((i, "g", kg, rg))
    if A is None:
        return out
    return {(i, n): k * A + r for i, n, k, r in out}


def n2(labels, b, t=None):
    """(N2) relations: (i, frozenset of the two other sites) with both balances vanishing."""
    S = sites(labels, b, t)
    res = set()
    for i, (kind, _) in enumerate(labels, 1):
        f = next(s for s in S if s[:2] == (i, "f"))
        g = next(s for s in S if s[:2] == (i, "g"))
        others = [s for s in S if s[0] != i]
        for y, w in product(others, repeat=2):
            if y == w:
                continue
            if kind == "R":   # split f + y = g + w
                ok = y[2] - w[2] == g[2] - f[2] and y[3] - w[3] == g[3] - f[3]
            else:             # one side f + g = y + w
                ok = y[2] + w[2] == f[2] + g[2] and y[3] + w[3] == f[3] + g[3]
            if ok:
                res.add((i, frozenset([y[:2], w[:2]])))
    return res


def sidon_hits(labels, b, A, t=None):
    """Sidon violations of I through a whole rec pair, in (N2) form."""
    V = sites(labels, b, t, A)
    keys = sorted(V)
    assert len(set(V.values())) == len(V)
    out = set()
    for i, (kind, _) in enumerate(labels, 1):
        fi, gi = V[(i, "f")], V[(i, "g")]
        others = [k for k in keys if k[0] != i]
        for y, w in product(others, repeat=2):
            if y != w and (fi + V[y] == gi + V[w] or fi + gi == V[y] + V[w]):
                # the (N2) form is fixed by the label's kind; the other shape is REACHIND8 cases 1 / 4 (no pattern)
                if kind == "R" and fi + V[y] == gi + V[w] or kind == "T" and fi + gi == V[y] + V[w]:
                    out.add((i, frozenset([y, w])))
                else:
                    raise AssertionError(("case 1/4 relation", labels, b, i, y, w))
    return out


def is_sidon(labels, b, A, t=None):
    I = sorted(sites(labels, b, t, A).values())
    s = [x + y for x, y in combinations_with_replacement(I, 2)]
    return len(s) == len(set(s))


def main():
    t0 = time.time()
    print("# REACHIND_N2 (t-ad0b75f466): base/shift conditions that kill every (N2) relation of REACHIND8")
    # 1. Lemma 2
    for K in range(3, 10):
        for b in range(2, 41):
            assert min_D(b, K) == b * (b - 1) ** 2, (b, K)
    print("Lemma 2: min |D| == b(b-1)^2 for every b = 2..40, K = 3..9: OK")
    assert all(min_D(b, K) is None for b in range(2, 41) for K in (1, 2))
    print("  K <= 2: no admissible (N2) coefficient pattern at all, b = 2..40: OK")
    # label lists
    L = [(name, labels) for name, a, bb, s, labels in it.rows()]
    for a in range(5, 22, 2):
        for bb in range(a, 22, 2):
            s, sums, lens = induced_b.realization(a, bb)
            L.append((f"sweep F({a},{bb})", [("R", sums[0]), ("R", sums[1]), ("T", lens[1]), ("T", lens[0])]))
    SHARP = [("T", 126), ("R", 127), ("R", 1)]
    # 2. agreement with reachind8.patterns at b = 7
    for name, labels in L + [("sharp", SHARP)]:
        mine = sorted((i, tuple(sorted(j for j, _ in ys))) for i, ys in n2(labels, 7))
        theirs = sorted((p[0], tuple(sorted(j for j, _ in p[2]))) for p in patterns(labels) if p[3] is None)
        assert mine == theirs, (name, mine, theirs)
    print(f"own (N2) formula == reachind8.patterns label-only relations at b = 7 on {len(L) + 1} label lists: OK")
    # 3. Lemma 1 both ways, bases 2..16, zero shift and two shifts
    shifts = lambda K: [None, [1] * K, [(-1) ** j * j for j in range(1, K + 1)]]
    nchk = 0
    for name, labels in L + [("sharp", SHARP)]:
        for b in range(2, 17):
            for t in shifts(len(labels)):
                A = 10 ** 12
                rel = n2(labels, b, t)
                assert {(i, frozenset(ys)) for i, ys in rel} == sidon_hits(labels, b, A, t), (name, b, t)
                if is_sidon(labels, b, A, t):
                    assert not rel
                nchk += 1
    print(f"Lemma 1: (N2) relations == Sidon violations of I through a whole rec pair, {nchk} (list, base, shift) "
          f"cases, A0 = 10^12; Sidon(I) => no (N2): OK")
    # 4./5. base 7 and the base sweep
    print("label lists: M, base-7 size condition 252 > 2M, b_min = least b with b(b-1)^2 > 2M, "
          "#(N2) at b = 2..16 (zero shift)")
    for name, labels in L + [("sharp", SHARP)]:
        M = max(v for _, v in labels)
        bmin = next(b for b in range(2, 10 ** 4) if b * (b - 1) ** 2 > 2 * M)
        counts = [len(n2(labels, b)) for b in range(2, 17)]
        for b in range(2, 17):
            if b * (b - 1) ** 2 > 2 * M and len(labels) >= 3:
                assert counts[b - 2] == 0, (name, b)
        print(f"  {name}: labels={labels} M={M} 252>2M={252 > 2 * M} b_min={bmin} (N2)@7={counts[5]} "
              f"counts={counts}")
    # 6. sharpness
    rel = n2(SHARP, 7)
    assert rel and 2 * max(v for _, v in SHARP) == 7 * 36 + 2
    pr = [p for p in patterns(SHARP) if p[3] is None]
    assert pr
    print(f"sharpness: labels {SHARP}, 2M = 254 = 7*6^2 + 2: (N2) relations at b = 7: "
          f"{sorted((i, sorted(ys)) for i, ys in rel)}; reachind8.patterns label-only: {pr}")
    print("ALL CHECKS PASSED")
    print(f"done in {time.time() - t0:.0f} s", file=sys.stderr)


if __name__ == "__main__":
    main()

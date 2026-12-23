"""REACHIND6 (Erdos #530, BOUND P5j, t-bd10a985a6): (Z-free) for INDUCED_TERM's pad layouts on general cores.

REACHIND6.md section 2 proves: let the pads have distinct centre indices k >= k_min >= 1 at spacing beta, a sum label s
padded by (s - beta k, beta k), a length label d by (beta k, beta k + d).  If
  (C1)  beta * k_min > R_X + S + D        (R_X = max |x| over the core, S / D = max sum / length label value), and
  (C2)  beta * g > max |Delta|, g = least gap between two centres, Delta = the residual differences (section 2),
then (Z-free) holds: for every label, the pairs of X u P with its sum / length are exactly its completions.
(all label values >= 1).  For induced_term.build (beta = B0 = 4 span + 1, k from sidon_et >= 1) both follow from
  (Hb)  max |x| <= 4 max X + 2 max label value      (true whenever X >= 0);
for reachind.active_layout (beta = spacing > max label, k = h + e) (C2) is automatic (g >= 2) and (C1) is
  (Ha)  spacing * (h + 1) > R_X + S + D.
This script, for each core, recovers beta and the centres from the pads the UNCHANGED layout code returns, asserts
(C1), (C2), the build corollary (Hb), and checks (Z-free) exactly (every X u P pair with a label's value), on
  1. INDUCED_B / INDUCED5 rows (it.rows) under induced_term.build (final T4, L = 7) and reachind.active_layout;
  2. every INDUCED_B / INDUCED5 realization of the induced_term sweep (odd 5 <= a <= b <= 21), under build;
  3. six seeded random cores (seed 530; two with negative sites), both layouts;
  4. a negative control: a core with one site far below 0 violating (C1)/(Hb); the exact check finds the (Z) pair.
Run (from this directory):  python3 -B reachind6.py > reachind6.log
Imports induced_term, reachind, induced_b, induced5, reach_fastrefine unchanged.  Deterministic; timings on stderr.
"""
import random
import sys
import time
from itertools import combinations
from pathlib import Path

if not __debug__:
    raise RuntimeError("run with assertions enabled")
HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "upper-marginal-sharp" / "terminal")]
from reach_fastrefine import thresholds
import induced_term as it
from reachind import active_layout
import induced_b
import induced5

T4_FINAL = thresholds(7, "final")[3]


def centres(pads, beta):
    """Centre index of every pad: its P+ site (the beta*k site) divided by beta."""
    ks = {}
    for c, prs in pads.items():
        for u, v in prs:
            t = v if c[0] == "R" else u           # sum pad (s - t, t); length pad (t, t + d)
            assert t % beta == 0 and (u, v) == ((c[1] - t, t) if c[0] == "R" else (t, t + c[1]))
            ks[(u, v)] = t // beta
    return ks


def delta_set(labels):
    """Residual differences (section 2): s - s' - a, d + a1 - a2, d - s1 + s2 (a, a1, a2 in {0} u lengths)."""
    S = [v for t, v in labels if t == "R"]
    Dl = [v for t, v in labels if t == "T"]
    A = [0] + Dl
    out = {s - s2 - a for s in S for s2 in S for a in A}
    out |= {sg * d + a1 - a2 for d in Dl for a1 in A for a2 in A for sg in (1, -1)}
    out |= {sg * d - s1 + s2 for d in Dl for s1 in S for s2 in S for sg in (1, -1)}
    return out


def conditions(X, labels, pads, beta):
    ks = centres(pads, beta)
    k = sorted(ks.values())
    assert k and k[0] >= 1 and len(set(k)) == len(k), "distinct centres >= 1"
    assert all(v >= 1 for _, v in labels), "label values >= 1"
    g = min((y - x for x, y in zip(k, k[1:])), default=10 ** 18)
    RX = max(abs(x) for x in X)
    S = max([v for t, v in labels if t == "R"], default=0)
    D = max([v for t, v in labels if t == "T"], default=0)
    dl = delta_set(labels)
    c1 = beta * k[0] > RX + S + D
    c2 = beta * g > max(map(abs, dl))
    return c1, c2, dict(beta=beta, kmin=k[0], gap=g, RX=RX, S=S, D=D, maxDelta=max(map(abs, dl)), npads=len(k))


def zfree(X, labels, pads):
    """Exact: for every label, {X u P pairs with its value} == its completions.  Returns the (Z) pairs found."""
    XP = set(X) | {v for prs in pads.values() for pr in prs for v in pr}
    assert len(XP) == len(X) + 2 * sum(len(p) for p in pads.values())
    bad = []
    for c in labels:
        val = {frozenset((y, w)) for y in XP
               for w in ((c[1] - y,) if c[0] == "R" else (y + c[1],)) if w in XP and w != y}
        comp = {frozenset(e) for e in combinations(X, 2) if c in it.rels(*e, labels)} | {frozenset(p) for p in pads[c]}
        assert comp <= val
        bad += [(c, tuple(sorted(e))) for e in val - comp]
    return bad, len(XP)


def check(tag, X, labels, layout, expect_ok=True):
    X = sorted(X)
    if layout == "build":
        span = max(X) + max(c[1] for c in labels)
        beta = 4 * span + 1
        _, _, _, pads, _, _, _ = it.build(X, labels, T4_FINAL, 7)
        hb = max(abs(x) for x in X) <= 4 * max(X) + 2 * max(c[1] for c in labels)
    else:
        beta = 149
        _, _, _, pads, _, _, _ = active_layout(X, labels, 26 ** 2, 26 ** 8, spacing=beta)
        hb = None
    c1, c2, info = conditions(X, labels, pads, beta)
    bad, nxp = zfree(X, labels, pads)
    if layout == "build":
        assert not hb or (c1 and c2), "(Hb) => (C1) and (C2)"
    else:
        assert info["gap"] >= 2 and c2, "(C2) is automatic for active_layout"
    if c1 and c2:
        assert not bad, "lemma violated"
    if expect_ok:
        assert c1 and c2 and not bad
    lab = ",".join(f"{'s' if t == 'R' else 'd'}{v}" for t, v in labels)
    print(f"  {tag} [{layout}] |X|={len(X)} X in [{X[0]},{X[-1]}] labels {lab}: beta={beta} k_min={info['kmin']} "
          f"pads={info['npads']} |XuP|={nxp}; R_X+S+D={info['RX'] + info['S'] + info['D']} "
          f"{'<' if c1 else '>='} beta*k_min={beta * info['kmin']}; gap g={info['gap']} max|Delta|={info['maxDelta']}; "
          f"(C1)={c1} (C2)={c2}{'' if hb is None else f' (Hb)={hb}'}; (Z) pairs: {len(bad)}"
          + (f" {bad}" if bad else ""), flush=True)
    return bad


def rand_core(rng, n, lo, hi):
    while True:
        X = sorted(rng.sample(range(lo, hi + 1), n))
        sums = sorted({u + v for u, v in combinations(X, 2) if u + v > 0})
        lens = sorted({v - u for u, v in combinations(X, 2)})
        labels = [("R", s) for s in rng.sample(sums, 2)] + [("T", d) for d in rng.sample(lens, 2)]
        if max(v for _, v in labels) < 149:
            return X, labels


def main():
    t0 = time.time()
    print("# REACHIND6 (t-bd10a985a6): (Z-free) for INDUCED_TERM's pad layouts; conditions (C1), (C2), (Hb)")
    print(f"1. it.rows() under induced_term.build (final T4 = {T4_FINAL}, L = 7) and reachind.active_layout (T4 = 676)")
    for name, a, b, s, labels in it.rows():
        for lay in ("build", "active"):
            check(f"{name} F({a},{b})", s, labels, lay)
    print("2. induced_term sweep realizations, odd 5 <= a <= b <= 21, under build")
    n = 0
    for a in range(5, 22, 2):
        for b in range(a, 22, 2):
            s, sums, lens = induced_b.realization(a, b)
            lb = [("R", sums[0]), ("R", sums[1]), ("T", lens[1]), ("T", lens[0])]
            out = [check(f"INDUCED_B F({a},{b})", s, lb, "build")]
            if b >= 7:
                s5, lens5 = induced5.realization(a, b)
                out.append(check(f"INDUCED5 F({a},{b})", s5, [("T", d) for d in lens5], "build"))
            n += len(out)
    assert n == 89
    print(f"   {n} sweep cores: (C1), (C2), (Hb) hold and no (Z) pair")
    print("3. seeded random cores (random.Random(530)), 2 sum + 2 length labels taken from the core's own pairs")
    rng = random.Random(530)
    for j, (nx, lo, hi) in enumerate([(10, 0, 60), (12, 0, 70), (14, 0, 70), (16, 1, 74), (12, -20, 60), (14, -30, 50)]):
        X, labels = rand_core(rng, nx, lo, hi)
        for lay in ("build", "active"):
            check(f"random#{j + 1} seed530", X, labels, lay)
    print("4. negative control: (C1)/(Hb) violated by one far negative site x = s' - B0 - d (build layout)")
    X0, lab0 = [0, 3, 10, 25], [("R", 13), ("R", 28), ("T", 7), ("T", 15)]
    B0 = 4 * (max(X0) + max(v for _, v in lab0)) + 1
    x = 13 - B0 - 7                                    # |x - (13 - B0)| = 7: x and the first sum pad's P- site
    bad = check("control", X0 + [x], lab0, "build", expect_ok=False)
    assert bad == [(("T", 7), (x, 13 - B0))], bad
    print(f"   the (Z) pair {{{x}, {13 - B0}}} (core site, pad site of s13 at k=1) has length 7 = label d7: "
          f"(Z-free) fails once (C1) fails, so (C1) cannot simply be dropped")
    print("ALL CHECKS PASSED")
    print(f"done in {time.time() - t0:.1f} s", file=sys.stderr)


if __name__ == "__main__":
    main()

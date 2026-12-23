"""REACHIND8 (Erdos #530, BOUND P5l, t-f6a3211349): (S1*) for non-down-closed Q on INDUCED_TERM's 7^i hosts.

REACHIND8.md proves: under scale separation (H) and (Z-free), (S1*) holds for a set Q of queried labels iff the
explicit condition (N_Q) holds: for each c_i in Q, no "pattern" (REACHIND8.md section 2) is realised whose recorded
sites of index > i all lie outside Q.  A pattern with one core site forbids one explicit value z in X u P (a finite list
per label); a pattern with two recorded sites is a relation among 7^j, s_j, d_j alone.
This script, on INDUCED_B's active REACHIND row:
  1. lists every pattern by the closed formulas (enumerating coefficient/residual balances, no four-set search) and
     checks that the realised ones are exactly the stray four-sets found by reachind4.classify's brute force;
  2. evaluates (N_Q) for every Q (all 16 subsets of the 4 labels);
  3. for Q = {c_1} (N_Q fails, the REACHIND4 3(b) counterexample) and for three non-down-closed Q meeting (N_Q):
     {c_1, c_2}, {c_2}, {c_3}: cuts the pads of the other labels (reachind4.cut) and runs reachind2.check_row, unchanged,
     which asserts (S1*)-(S4), (G0)-(G3) and the refiner's REACHIND-shaped output.
Run (from this directory):  python3 -B reachind8.py > reachind8.log
Imports reach_fastrefine, reachind, reachind2, reachind4, induced_term unchanged.  Deterministic; timings on stderr.
"""
import sys
import time
from itertools import combinations, product
from pathlib import Path

if not __debug__:
    raise RuntimeError("run with assertions enabled")
HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "upper-marginal-sharp" / "terminal")]
import induced_term as it
from reachind import make_row
from reachind2 import check_row
from reachind4 import coeffs, pad_label, classify, cut


def sites_formula(labels):
    """Recorded sites of the 7^i layout as (index, name, A-coefficient, residual) from section 1's formulas."""
    out = []
    for i, (kind, v) in enumerate(labels, 1):
        out.append((i, "f", -i, -7 ** i))
        out.append((i, "g", i, 7 ** i + v) if kind == "R" else (i, "g", -i, -7 ** i + v))
    return out


def patterns(labels):
    """Every type-(D) pattern through rec(c_i): (i, shape, deep sites, z) with z = the forced core value or None
    (label-only relation, already known to hold).  shape 'one' = rec on one side, 'split' = f_i, g_i on opposite sides."""
    S = sites_formula(labels)
    CORE = (0, "z", 0, None)
    res = []
    for i in range(1, len(labels) + 1):
        f = next(s for s in S if s[0] == i and s[1] == "f")
        g = next(s for s in S if s[0] == i and s[1] == "g")
        others = [s for s in S if s[0] != i] + [CORE]
        for y, w in product(others, repeat=2):
            if y is CORE and w is CORE or y == w:
                continue
            for shape in ("one", "split"):
                if shape == "one":       # f + g = y + w
                    if y > w and CORE not in (y, w):
                        continue          # unordered
                    if f[2] + g[2] != y[2] + w[2]:
                        continue
                    lhs, rhs = f[3] + g[3], [y, w]
                else:                    # f + y = g + w  (the other split g + y = f + w is the same with y <-> w)
                    if f[2] + y[2] != g[2] + w[2]:
                        continue
                    lhs, rhs = None, None
                rec = [s for s in (y, w) if s is not CORE]
                if shape == "one":
                    total = f[3] + g[3] - sum(s[3] for s in rec)
                else:
                    # f + y = g + w: core value forced from the residual balance
                    if y is CORE:
                        total = g[3] + w[3] - f[3]
                    elif w is CORE:
                        total = f[3] + y[3] - g[3]
                    else:
                        total = f[3] + y[3] - g[3] - w[3]
                if CORE in (y, w):
                    z = total
                elif total != 0:
                    continue          # label-only relation fails: no stray
                else:
                    z = None
                js = tuple(sorted(s[0] for s in rec))
                assert max(js) > i, "(D): every non-(Z) pattern has a deeper index (section 2 lemma)"
                res.append((i, shape, tuple(sorted((s[0], s[1]) for s in rec)), z))
    return sorted(set(res), key=str)


def realised(row, pats):
    sh = row["shift"]
    XP = {z - sh for z in row["X"]} | {v - sh for p in pad_label(row) for v in p}
    return [p for p in pats if p[3] is None or p[3] in XP]


def NQ(pats_real, Q):
    """(N_Q): the realised patterns through rec(c_i), c_i in Q, whose deeper recorded indices all lie outside Q."""
    return [p for p in pats_real if p[0] in Q and not any(j in Q for j, _ in p[2] if j > p[0])]


def main():
    t0 = time.time()
    print("# REACHIND8 (t-f6a3211349): (N_Q) for non-down-closed Q on INDUCED_TERM's 7^i hosts")
    for name, a, b, s, labels in it.rows():
        if name != "INDUCED_B":
            continue
        row = make_row(name, a, b, s, labels, True)
        A, co, idx = coeffs(row)
        sh = row["shift"]
        # the formula sites agree with the built row
        form = {(i, n): (k, r) for i, n, k, r in sites_formula(labels)}
        for c_i, c in enumerate(labels, 1):
            fv, gv = row["rec"][c]
            assert co[fv] == form[(c_i, "f")] and co[gv] == form[(c_i, "g")]
        pats = patterns(labels)
        print(f"active {name} F({a},{b}) labels={labels} sites={len(row['C'])} A={A}")
        print(f"  section-2 patterns by formula (i, shape, deep sites, forced core z / None = label-only relation "
              f"that holds): {len(pats)}")
        for p in pats:
            print(f"    {p}")
        real = realised(row, pats)
        print(f"  realised in X u P: {real}")
        brute = classify(row)
        bset = sorted((i, js, core) for (i, js, core) in brute)
        fset = sorted((i, tuple(sorted(j for j, _ in p[2])), (p[3],) if p[3] is not None else ())
                      for p in real for i in [p[0]])
        assert bset == fset, (bset, fset)
        print("  formula patterns realised == brute-force strays through a whole recorded pair: OK")
        K = len(labels)
        print("  (N_Q) for all Q (down = depth-down-closed):")
        for r in range(K + 1):
            for Q in combinations(range(1, K + 1), r):
                Qs = set(Q)
                down = all(j in Qs for i in Qs for j in range(i + 1, K + 1))
                bad = NQ(real, Qs)
                if down:
                    assert not bad, "REACHIND4 corollary"
                print(f"    Q={sorted(Qs)} down={down} (N_Q) {'holds' if not bad else 'FAILS: ' + str(bad)}")
        for keep in ({1}, {1, 2}, {2}, {3}):
            r2 = cut(row, keep, "Q=" + ",".join(f"c{i}" for i in sorted(keep)))
            bad = NQ(realised(r2, pats), keep)
            print(f"active {name}, pads outside Q={sorted(keep)} cut, sites={len(r2['C'])}: (N_Q) "
                  f"{'holds' if not bad else 'FAILS'}", flush=True)
            if bad:
                try:
                    check_row(r2)
                except AssertionError as e:
                    print(f"  check_row refuses, as predicted: AssertionError({e})")
                else:
                    raise AssertionError("(N_Q) fails but check_row passed")
            else:
                check_row(r2)
            print(f"    row {sorted(keep)}: {time.time() - t0:.0f} s", file=sys.stderr, flush=True)
    print("ALL CHECKS PASSED")
    print(f"done in {time.time() - t0:.0f} s", file=sys.stderr)


if __name__ == "__main__":
    main()

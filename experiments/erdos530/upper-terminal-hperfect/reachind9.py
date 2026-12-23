"""REACHIND9 (Erdos #530, BOUND P5m, t-9b3d27cc30): the load hypotheses (G0)-(G3) of REACHIND2's lemma on
INDUCED_TERM's 7^i pad layouts, from explicit core/label parameters.

  1. REACHIND2's four rows: the paper bounds of REACHIND9.md section 3 (P*_bd, V*_bd, sigma bounds, (Grec), Q)
     computed from the parameters alone, then reachind2.check_row run UNCHANGED; its measured P*, V*, and
     surviving stray loads must lie below the paper bounds, and the paper bounds below l^2 / l^3.
  2. the 89 INDUCED_B / INDUCED5 sweep cores (odd 5 <= a <= b <= 21, as in REACHIND6) under induced_term.build at
     the final T4 (L = 7) and the ordinary table at l = 49: every sufficient condition of Theorem 1 checked
     (parameters only, no four-set enumeration).

Imports reach_fastrefine, induced_term, reachind, reachind2, induced_b, induced5 unchanged.  Deterministic;
timings on stderr only; refuses to run without assertions.
"""
import contextlib
import io
import re
import sys
import time
from collections import Counter
from itertools import combinations
from math import comb
from pathlib import Path

if not __debug__:
    raise RuntimeError("run with assertions enabled")
HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "upper-marginal-sharp" / "terminal")]
from reach_fastrefine import thresholds
import induced_term as it
import induced_b
import induced5
from reachind import make_row, active_layout
from reachind2 import check_row

T4_FINAL = thresholds(7, "final")[3]


def sidon(E):
    s = [a + b for a, b in combinations(E, 2)] + [2 * a for a in E]
    return len(set(s)) == len(s)


def params(X, labels, layout, ell):
    """Theorem 1's parameters and bounds for core X, labels, layout ('build' idle at l=49 / 'active' at l=26)."""
    T1, T2, T3, T4, T5 = thresholds(ell, "ordinary")
    K = len(labels)
    if layout == "build":
        T4lay = T4_FINAL
        _, _, rec, pads, cls, _, _ = it.build(X, labels, T4lay, 7)
        V = max(v for _, v in labels)
        beta = 4 * (max(X) + V) + 1
        A = 7 ** 16 // 12
    else:
        T4lay = ell ** 2
        _, _, rec, pads, cls, _, _ = active_layout(X, labels, T4lay, ell ** 8)
        beta = 149
        A = ell ** 8 // 12
    V = max(v for _, v in labels)
    lab = Counter(e for c in labels for e in cls[c])
    x = {c: len(cls[c]) for c in labels}
    single = {c: sum(lab[e] == 1 for e in cls[c]) for c in labels}
    mu = {c: x[c] - single[c] for c in labels}
    m = {c: len(pads[c]) for c in labels}
    D = {c: x[c] + m[c] for c in labels}
    N = sum(m.values())
    n = len(X)
    rs = max(Counter(u + v for u, v in combinations(X, 2)).values())
    rd = max(Counter(v - u for u, v in combinations(X, 2)).values())
    R = rs + rd
    deg = Counter(z for e in lab for z in e)
    Delta = max(deg.values())
    # Lemma 1 (which labels are queried)
    if T4lay >= T4:
        Q = list(labels)
        assert all(single[c] + m[c] >= T4 for c in Q), "(G0) from the layout"
    else:
        assert max(max(x[c], T4lay + mu[c]) for c in labels) < T4, "(Q-idle)"
        Q = []
    assert all(D[c] >= T4 for c in Q) and all(D[c] < T4 for c in labels if c not in Q)
    out = [c for c in labels if c not in Q]
    # (H) of REACHIND4: 4B < A
    padsites = [v for c in pads for p in pads[c] for v in p]
    B = max(max(map(abs, list(X) + padsites)), V) + 7 ** K
    assert 4 * B < A, "(H)"
    # residual window and centre set
    lo, hi = min(min(X), 0), max(max(X), V)
    cen = sorted({(p[1] if c[0] == "R" else p[0]) // beta for c in pads for p in pads[c]})
    assert len(cen) == N and all((p[1] if c[0] == "R" else p[0]) % beta == 0 for c in pads for p in pads[c])
    assert sidon(cen), "pad centres form a Sidon set"
    pairs_e = list(lab)
    base_P = max([2] + [D[c] for c in out] +
                 [R - 2 + sum(m[c] + 1 for c in labels if c in out and e in cls[c]) for e in pairs_e] +
                 [R - 2])
    base_V = max([D[c] for c in out] +
                 [((n - 1) * (R - 2) + 3 * sum(m[c] + 1 for e in pairs_e if z in e for c in out if e in cls[c])) // 3
                  for z in X])
    grec = max([3 * (2 * K - 1)] + [D[c] + 3 * (2 * K - 2) for c in out])
    res = dict(K=K, n=n, R=R, Delta=Delta, N=N, Q=len(Q), beta=beta, lo=lo, hi=hi, base_P=base_P,
               base_V=base_V, grec=grec, T4=T4, T5=T5, ell=ell, mu=max(mu.values()), Dmax=max(D.values()))
    assert Delta < T1, "(G1)"
    assert grec < T4, "(Grec)"
    if layout == "build":
        assert beta > 2 * (hi - lo), "(C3)"
        sP = max(3 * (2 * K - 1), 60)
        sV = 3 * comb(2 * K, 3) + 24 * N + 48
        res.update(sP=sP, sV=sV, Pbd=base_P + sP, Vbd=base_V + sV)
        assert res["Pbd"] < T4, "(G2) from Theorem 1"
        assert res["Vbd"] < T5, "(G3) from Theorem 1"
    else:
        e = cen
        gap = min(b - a for a, b in zip(e, e[1:]))
        res.update(gap=gap, c3a=hi - lo < beta, c3b=beta * gap > 2 * (hi - lo))
        assert res["c3a"] and res["c3b"], "(C3-act)"
    return res


def show(tag, r):
    s = (f"  {tag}: K={r['K']} n={r['n']} R={r['R']} Delta={r['Delta']} N={r['N']} mu={r['mu']} Dmax={r['Dmax']} "
         f"Q={r['Q']}/{r['K']} beta={r['beta']} hi-lo={r['hi'] - r['lo']} Grec<={r['grec']}<{r['T4']}")
    if "Pbd" in r:
        s += f" P*<={r['base_P']}+{r['sP']}={r['Pbd']}<{r['T4']} V*<={r['base_V']}+{r['sV']}={r['Vbd']}<{r['T5']}"
    else:
        s += f" gap={r['gap']} P*<={r['base_P']}+sigma_P^P V*<={r['base_V']}+sigma_V^P"
    print(s)


def main():
    t0 = time.time()
    print("# REACHIND9 (t-9b3d27cc30): (G0)-(G3) for INDUCED_TERM's 7^i pad layouts from core/label parameters")
    print("1. REACHIND2's four rows: Theorem 1 bounds, then reachind2.check_row unchanged")
    pat_s = re.compile(r"surviving the Q-queries: (\d+) per pair, (\d+) per vertex")
    pat_g = re.compile(r"P\*=(\d+) < \d+, V\*=(\d+) < ")
    for active in (False, True):
        for name, a, b, s, labels in it.rows():
            lay = "active" if active else "build"
            r = params(sorted(s), labels, lay, 26 if active else 49)
            show(f"{'active' if active else 'published'} {name} F({a},{b})", r)
            row = make_row(name, a, b, s, labels, active)
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                check_row(row)
            txt = buf.getvalue()
            print(txt, end="")
            sp, sv = map(int, pat_s.search(txt).groups())
            Pm, Vm = map(int, pat_g.search(txt).groups())
            if active:
                # Q = all: every stray with a recorded site is dead, so the surviving strays are the P-strays
                assert Pm == r["base_P"] + sp and Vm == r["base_V"] + sv
                print(f"   measured sigma_P^P={sp}, sigma_V^P={sv}: P*={Pm} = {r['base_P']}+{sp}, V*={Vm} = {r['base_V']}+{sv}")
            else:
                assert sp <= r["sP"] and sv <= r["sV"] and Pm <= r["Pbd"] and Vm <= r["Vbd"]
                print(f"   measured sigma {sp}/{sv} <= {r['sP']}/{r['sV']}; P*={Pm} <= {r['Pbd']}, V*={Vm} <= {r['Vbd']}")
    print("2. sweep cores, odd 5 <= a <= b <= 21, induced_term.build at final T4, ordinary table at l = 49")
    cnt, worstP, worstV = 0, 0, 0
    for a in range(5, 22, 2):
        for b in range(a, 22, 2):
            s, sums, lens = induced_b.realization(a, b)
            todo = [(f"INDUCED_B F({a},{b})", s, [("R", sums[0]), ("R", sums[1]), ("T", lens[1]), ("T", lens[0])])]
            if b >= 7:
                s5, lens5 = induced5.realization(a, b)
                todo.append((f"INDUCED5 F({a},{b})", s5, [("T", d) for d in lens5]))
            for tag, X, lb in todo:
                r = params(sorted(X), lb, "build", 49)
                cnt += 1
                worstP, worstV = max(worstP, r["Pbd"]), max(worstV, r["Vbd"])
                if (a, b) in ((5, 5), (21, 21), (5, 21)):
                    show(tag, r)
    assert cnt == 89
    print(f"   {cnt} sweep cores: (H), (C3), (Q-idle), (G1), (Grec), (G2), (G3) all hold; "
          f"largest P*_bd={worstP} < 2401, largest V*_bd={worstV} < 117649")
    print("ALL CHECKS PASSED")
    print(f"done in {time.time() - t0:.0f} s", file=sys.stderr)


if __name__ == "__main__":
    main()

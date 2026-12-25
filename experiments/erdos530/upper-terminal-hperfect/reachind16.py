"""REACHIND16 (Erdos #530, BOUND P5u, t-ea24ee926d): is there an a-priori bound on C* = max_t C(t), the number of
admissible ordered configurations of REACHIND11 Theorem 4, for in-scope active layouts at ell = 26?

  1. [paper proof, checked] the signed-residual form: C(t_v) = 2 #{(p, q1, q2) : phi_v + phi_p - phi_q1 - phi_q2
     = +-beta and #neg{phi_v, phi_p} = #neg{phi_q1, phi_q2}}, phi(centre) = 0, phi(T d) = d, phi(R s) = -s.
     Checked against reachind11.bound_W (Theorem 4, no block filter) on REACHIND11's labels and random sets.
  2. [paper proof + exact] the N cap: active_layout's 3 max|site| < M/12 fails for every N >= 3120; with
     need >= 676 - 148 = 528 per label this allows at most 5 labels.
  3. [exact] the family T148, T147, ...: C* = 4k(k-1).
  4. [exact] outcome (b): labels T1, T2, T3, T4, T148 on X = [0, 148] pass every active_layout assertion,
     (C3-act) and beta in |Lambda|, with C*(Thm 4) = 116 > 102 and, in label order (T148, T2, T3, T1, T4), the best of the 120 orders,
     C*(Thm 4') = 68 > 50 and W*(Thm 4') = 17989 > ell^3,
     yet the exact sigma^P_V (reachind10.count_fast) is 421.
Imports reachind, reachind10, reachind11 unchanged.  Deterministic; timings on stderr; refuses to run without
assertions.
"""
import random
import sys
import time
from itertools import product
from pathlib import Path

if not __debug__:
    raise RuntimeError("run with assertions enabled")
HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "upper-marginal-sharp" / "terminal")]
from mobterm import sidon_et
from reachind import active_layout
from reachind10 import residual_sets, lam, count_fast, loads
from reachind11 import bound_W, site_types, kappa_of

ELL, BETA = 26, 149
T4, M = ELL ** 2, ELL ** 8


def C_phi(labels, beta=BETA):
    """C(t) for every type by the signed-residual form (section 1 of the note)."""
    ph = {}
    for c in labels:
        ph[(c, 0)] = 0
        ph[(c, 1)] = -c[1] if c[0] == "R" else c[1]
    vals = list(ph.values())
    out = {}
    for tv, fv in ph.items():
        n = sum(1 for x, y1, y2 in product(vals, repeat=3)
                if (fv < 0) + (x < 0) == (y1 < 0) + (y2 < 0) and abs(fv + x - y1 - y2) == beta)
        out[tv] = 2 * n
    return out


def C_types(labels, beta=BETA):
    """REACHIND11's Theorem 4 count without pads (every label has pads in scope, need >= 528)."""
    types = site_types(labels)
    TT = list(types)
    out = {}
    for tv in TT:
        n = 0
        for t2, t3, t4 in product(TT, repeat=3):
            n += kappa_of([(tv, 1), (t2, 1), (t3, -1), (t4, -1)], types, beta) is not None
            n += kappa_of([(t2, 1), (t3, 1), (tv, -1), (t4, -1)], types, beta) is not None
        out[tv] = n
    return out


def max_site(N):
    e = sidon_et(N)
    return BETA * (e[-1] + e[-1]) + 148


def main():
    t0 = time.time()
    print("# REACHIND16 (t-ea24ee926d): an a-priori bound on C* for in-scope active layouts")
    A0 = M // 12
    # 1. signed-residual form
    rnd = random.Random(16)
    ALL = [(c, v) for c in "RT" for v in range(1, BETA)]
    sets = [[("R", 112), ("R", 117), ("T", 37), ("T", 112)], [("T", 74), ("T", 75)], [("T", 51), ("T", 100)],
            [("T", 100), ("R", 50), ("R", 99)], [("R", 19), ("R", 56), ("R", 112)]]
    for i in range(300):
        pool = ALL if i % 2 else [(c, v) for c in "RT" for v in range(60, 90)]
        sets.append(rnd.sample(pool, rnd.randint(1, 5)))
    for L in sets:
        assert C_phi(L) == C_types(L), L
    print(f"1. signed-residual form of C(t) agrees with REACHIND11's Theorem 4 count on {len(sets)} label sets "
          f"(REACHIND11's five cores and 300 random sets of 1..5 labels)")
    # 2. N cap and label count
    first_bad = next(N for N in range(2400, 3200) if not 3 * max_site(N) < A0)
    assert all(3 * max_site(N) < A0 for N in range(1, first_bad, 97)) and 3 * max_site(first_bad - 1) < A0
    assert all(not 3 * max_site(N) < A0 for N in range(first_bad, 3121))
    # N >= 3121: e_last >= 2N(N-1)+1 since p >= N, so 3 max|site| >= 3*beta*2*(2N(N-1)+1), increasing in N
    assert 3 * BETA * 2 * (2 * 3121 * 3120 + 1) >= A0
    Nmax = first_bad - 1
    kmax = Nmax // (T4 - 148)
    print(f"2. N cap: 3 max|site| < M/12 = {A0} fails for every N >= {first_bad} (N = {first_bad} computed, "
          f"N >= 3121 by e_last >= 2N(N-1)+1), so N <= {Nmax}; need[c] >= {T4} - 148 = {T4 - 148}, so at most {kmax} labels")
    assert kmax == 5
    # 3. the consecutive-T family
    fam = []
    for k in range(2, 7):
        c = max(C_phi([("T", 148 - i) for i in range(k)]).values())
        assert c == 4 * k * (k - 1)
        fam.append(c)
    print(f"3. labels T148, T147, ..., (k = 2..6): C* = 4k(k-1) = {fam}")
    # 4. the in-scope counterexample
    X = list(range(BETA))
    for labels in ([("T", 1), ("T", 2), ("T", 3), ("T", 4), ("T", 148)],
                   [("T", 148), ("T", 2), ("T", 3), ("T", 1), ("T", 4)]):
        V = max(v for _, v in labels)
        lo, hi = min(min(X), 0), max(max(X), V)
        assert BETA > V and hi - lo < BETA
        _, _, _, pads, _, _, _ = active_layout(X, labels, T4, M, spacing=BETA)   # its own assertions
        N = sum(len(pads[c]) for c in labels)
        A, S = residual_sets(labels, pads)
        assert BETA in lam(A, S)
        W0, C0 = bound_W(labels, pads, BETA, use_blocks=False)
        W, C = bound_W(labels, pads, BETA, use_blocks=True)
        assert C0 == C_phi(labels)
        print(f"4. labels {labels}, X = [0,148]: blocks {[len(pads[c]) for c in labels]}, N = {N}; active_layout's "
              f"assertions, (C3-act) and beta in |Lambda| pass")
        print(f"   Theorem 4: C* = {max(C0.values())}, W* = {max(W0.values())};  Theorem 4': C* = "
              f"{max(C.values())}, W* = {max(W.values())};  ell^3 = {ELL ** 3}")
    assert max(C0.values()) == 116 > 102 and max(C.values()) == 68 > 50 and max(W.values()) > ELL ** 3
    t = time.time()
    fours, nrel, N = count_fast(labels, pads, BETA)
    sp, sv = loads(fours)
    assert sv <= max(W.values()) // 2 and sv < ELL ** 3 and sp <= 48
    print(f"   exact (reachind10.count_fast): P-strays = {len(fours)}, sigma^P_P = {sp}, sigma^P_V = {sv} < ell^3")
    print(f"    [count_fast {time.time() - t:.0f} s]", file=sys.stderr)
    print("   => outcome (b): an in-scope layout with C* > 50 (Theorem 4 and 4'); C*(Thm 4) = 116 > 102")
    print("ALL CHECKS PASSED")
    print(f"done in {time.time() - t0:.0f} s", file=sys.stderr)


if __name__ == "__main__":
    main()

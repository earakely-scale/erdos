"""REACHDENSE6 (P9y): stronger deletion lower bounds for the three 3-mark Ruzsa images of REACHDENSE4 section 4 (a).

A lift-or-delete repair picks eps_k in {0,1} for every double-lift element k and deletes a set D.  Every conflict
(rows of reachdense4.constraints for the extra marks 1 and 120) that is ACTIVE under eps must meet D.  A *core* is a
set of conflicts such that every eps assignment activates at least one of them; then D meets the union of the
core's elements.  Cores used here (conflicts with >= 3 double elements are ignored, which only weakens the bound):
  F  : a conflict with no double element that holds (forced, level 1);
  U  : a conflict with one double element k that holds at both eps_k = 0 and eps_k = 1;
  L2 : one conflict blocking eps_k = 0 and one blocking eps_k = 1 (level 2, as in reachdense4);
  B  : conflicts on one pair {a, b} of double elements (unary blocks on a or b, and conflicts whose only doubles are
       a and b) whose active assignments cover all of {0,1}^2.
Any y >= 0 with sum_{C contains v} y_C <= 1 for every element v gives |D| >= sum_C y_C (LP duality for hitting
sets).  We solve the fractional packing LP with scipy HiGHS, round y down to multiples of 1/Q, and verify the
packing constraints and the total in exact integer arithmetic.  If ceil(total) exceeds the slack
(p - 1) + #extra - ceil(4m/5), no lift-or-delete repair of that image keeps its 3 marks plus marks 1 and 120 at
density 4/5.

Run: python3 -IB reachdense6.py   (imports reachmob, ruzsa_marks, ruzsa_repair, reachdense4 unchanged)
"""
import sys
from collections import defaultdict
from itertools import combinations, product

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

sys.path.insert(0, ".")
import reachmob  # noqa: E402
from reachdense4 import constraints, packing  # noqa: E402
from ruzsa_marks import is_prime, primitive_root, power_table  # noqa: E402
from ruzsa_repair import Image  # noqa: E402

if not __debug__:
    raise RuntimeError("run with assertions enabled")

# (p, a, marks held, run the LP): the LP at p = 0.85m (83k cores) takes > 8 min, so there only the greedy packing is used
IMAGES = ((374719, 44471, (3, 5, 6), True), (374719, 89323, (4, 6, 7), True), (388403, 13261, (5, 6, 7), False))
EXTRA = (0, 1)
Q = 10**6
L2_PER_K = 3  # blocking conflicts kept per (k, value) when forming level-2 cores


def build(p, a, marks, M, tri):
    n = p * (p - 1)
    g = primitive_root(p)
    G = power_table(g, p)
    H = [int(G[(a * (y % (p - 1))) % (p - 1)]) for y in marks]
    i, j = tri[1:]
    lam = (marks[j] - marks[i]) * pow(H[j] - H[i], -1, p) % p
    d = (marks[i] - lam * H[i]) % p
    A = Image(p, a, lam, d)
    res = np.where(A.res == 0, n, A.res)
    dbl = res + n <= M
    inside = [k for k in range(8) if marks[k] < n and (lam * H[k] + d - marks[k]) % p == 0]
    assert sorted(inside) == sorted(tri)
    rows, seen = [], set()  # (elements tuple, doubles tuple, frozenset of active eps-assignments over doubles)
    for k in EXTRA:
        V, K, T = constraints(A, res, n, marks[k])
        y = marks[k]
        for v, c, t in zip(V.tolist(), K.tolist(), T.tolist()):
            coef = defaultdict(int)
            for x, cc in zip(v, c):
                if x >= 0:
                    coef[x] += cc
            els = tuple(sorted(coef))
            ds = tuple(x for x in els if dbl[x])
            if len(ds) > 2:
                continue
            act = frozenset(e for e in product((0, 1), repeat=len(ds))
                            if sum(coef[x] * b for x, b in zip(ds, e)) == t)
            # sanity: with all doubles at the low lift the integer equation is sum_c coef*res = y*(...) up to t*n
            if act and (y, els, act) not in seen:  # each y + s = s1 + s2 is listed twice (s1 <-> s2)
                seen.add((y, els, act))
                rows.append((els, ds, act, (y, tuple(v), tuple(c))))
    return res, dbl, rows, n


def cores(rows):
    out = []
    unary = defaultdict(list)   # (k, value) -> element tuples of conflicts blocking eps_k = value only
    binary = defaultdict(list)  # (a, b) -> (element tuple, active set over (eps_a, eps_b))
    nF = nU = 0
    for els, ds, act, raw in rows:
        if len(ds) == 0:
            out.append(("F", els, (raw,))); nF += 1
        elif len(ds) == 1:
            if len(act) == 2:
                out.append(("U", els, (raw,))); nU += 1
            else:
                (v,), = act
                unary[(ds[0], v)].append((els, raw))
        else:
            binary[ds].append((els, act, raw))
    for key in unary:
        unary[key].sort(key=lambda e: len(e[0]))
    nL2 = 0
    ks = sorted({k for k, _ in unary})
    for k in ks:
        for e0, r0 in unary.get((k, 0), [])[:L2_PER_K]:
            for e1, r1 in unary.get((k, 1), [])[:L2_PER_K]:
                out.append(("L2", tuple(sorted(set(e0) | set(e1))), (r0, r1))); nL2 += 1
    nB = 0
    for (a, b), lst in binary.items():
        opts = list(lst)
        for v in (0, 1):
            for els, raw in unary.get((a, v), [])[:2]:
                opts.append((els, frozenset((v, w) for w in (0, 1)), raw))
            for els, raw in unary.get((b, v), [])[:2]:
                opts.append((els, frozenset((w, v) for w in (0, 1)), raw))
        if len(opts) < 2:
            continue
        seen = set()
        for r in (2, 3, 4):
            for combo in combinations(range(len(opts)), r):
                cov = frozenset().union(*(opts[t][1] for t in combo))
                if len(cov) < 4:
                    continue
                if any(frozenset().union(*(opts[t][1] for t in combo if t != s)) == cov and len(cov) == 4
                       for s in combo):
                    continue  # not minimal
                els = tuple(sorted(set().union(*(opts[t][0] for t in combo))))
                if els not in seen:
                    seen.add(els)
                    out.append(("B", els, tuple(opts[t][2] for t in combo))); nB += 1
            if len(opts) > 12:
                break
    return out, dict(F=nF, U=nU, L2=nL2, B=nB)


def holds(raw, lift):
    y, v, c = raw
    lhs = sum(cc * lift[x] for x, cc in zip(v, c) if x >= 0)
    # rows of reachdense4.constraints: coef (1,1,-1) means y + L(s) = L(s1) + L(s2); (1,1,0) means 2y = L(s) + L(s1)
    return lhs == (y if c[2] == -1 else 2 * y)


def verify_core(raws, res, n, M):
    """Exact check, independent of the coefficient bookkeeping: under every lift choice of the core's elements,
    some conflict of the core holds as an integer equation (lifts r and r + n, the latter only if r + n <= M)."""
    els = sorted({x for _, v, _ in raws for x in v if x >= 0})
    choices = [(int(res[x]),) + ((int(res[x]) + n,) if int(res[x]) + n <= M else ()) for x in els]
    for lifts in product(*choices):
        lift = dict(zip(els, lifts))
        if not any(holds(r, lift) for r in raws):
            return False
    return True


def greedy_cert(cs, res, n, M):
    """Greedy family of pairwise disjoint cores (smallest first), each re-checked by brute force: an integer bound."""
    byset = {}
    for _, s, raws in cs:
        byset.setdefault(s, raws)
    used, k = set(), 0
    for s in sorted(byset, key=lambda s: (len(s), s)):
        if not used.intersection(s):
            assert verify_core(byset[s], res, n, M), s
            used.update(s)
            k += 1
    return k


def lp_bound(cs, nelem, res, n, M):
    byset = {}
    for _, s, raws in cs:
        byset.setdefault(s, raws)
    sets = sorted(byset)
    data, ri, ci = [], [], []
    for c, s in enumerate(sets):
        for v in s:
            ri.append(v); ci.append(c); data.append(1.0)
    Amat = csr_matrix((data, (ri, ci)), shape=(nelem, len(sets)))
    r = linprog(-np.ones(len(sets)), A_ub=Amat, b_ub=np.ones(nelem), bounds=(0, 1), method="highs")
    assert r.status == 0, r.message
    yq = [int(np.floor(max(0.0, x) * Q)) for x in r.x]
    load = defaultdict(int)
    for s, w in zip(sets, yq):
        for v in s:
            load[v] += w
    assert all(w <= Q for w in load.values())  # exact check of the packing constraints
    used = [s for s, w in zip(sets, yq) if w > 0]
    for s in used:  # every core with positive weight is re-checked by brute force over its lifts
        assert set(s) == {x for _, v, _ in byset[s] for x in v if x >= 0}
        assert verify_core(byset[s], res, n, M), s
    tot = sum(yq)
    return len(sets), len(used), -r.fun, tot, -(-tot // Q)


def main():
    C, I, X, _, ell, L = reachmob.make_row(3, True)
    m, M = ell**4, ell**8
    need = -(-4 * m // 5)
    marks = sorted(I)
    print(f"== active row k=3, m={m}, ceil(4m/5)={need}; extra marks {[marks[k] for k in EXTRA]}")
    for p, a, tri, use_lp in IMAGES:
        assert is_prime(p)
        res, dbl, rows, n = build(p, a, marks, M, tri)
        slack = p - 1 + len(EXTRA) - need
        cs, cnt = cores(rows)
        old = packing(sorted({s for t, s, _ in cs if t in ("F", "L2", "U")}))
        g_all = greedy_cert(cs, res, n, M)
        print(f"p={p} h=g^{a} marks {tri}: conflicts with <=2 doubles {len(rows)}; cores {cnt}")
        print(f"   greedy disjoint packing: level<=2 cores {old}; all cores {g_all} (each brute-force checked) "
              f"vs slack {slack}: {'EXCLUDED' if g_all > slack else 'not excluded'}", flush=True)
        if not use_lp:
            continue
        ns, nu, lpv, tot, lb = lp_bound(cs, p - 1, res, n, M)
        print(f"   LP over {ns} distinct cores {lpv:.2f} ({nu} cores used, each brute-force checked); "
              f"verified fractional packing {tot}/{Q} -> deletions >= {lb} vs slack {slack}: "
              f"{'EXCLUDED' if lb > slack else 'not excluded'}", flush=True)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()

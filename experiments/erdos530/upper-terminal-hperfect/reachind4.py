"""REACHIND4 (Erdos #530, BOUND P5h, t-198427c65c): (S1*) on INDUCED_TERM's 7^i hosts, general cores and mixed Q.

REACHIND4.md section 2 proves: if A > 4B (scale separation) then every stray four-set that contains a whole recorded
pair rec(c_i) is either
  (Z) rec(c_i) plus a pair of X u P, not a completion, with the sum / length of c_i, or
  (D) a four-set meeting rec(c_j) for some deeper index j > i, with index pattern among
      {2i}, {j, 2i-j} (0<j<2i, j != i), {j, j-2i} (j > 2i), {j+2i}.
So with no (Z) pair, (S1*) holds for every depth-down-closed Q.  This script checks, on INDUCED_B's two REACHIND rows:
  1. scale separation and the (Z) pair count (X u P pairs with a label's value = completions exactly);
  2. ALL additive four-sets: every one with a whole recorded pair is of type (D) (none of type (Z)); prints the patterns;
  3. a mixed down-closed Q (active INDUCED_B with label 1's pads cut so D_1 < ell^2, Q = labels 2..4):
     reachind2.check_row, unchanged, asserts (S) and the lemma's conclusion with the unchanged refiner;
  4. route (b): Q = {label 1} only (pads of labels 2..4 cut), not down-closed: the refiner's rule-4 "Yes" on rec(1)
     inserts the edges {f_2, 77} and {40, g_2}; the final table (L = 6), run fresh on F u U = C as in REACHIND,
     queries the same rec(1) and inserts the same two edges.
Run (from this directory):  python3 -B reachind4.py > reachind4.log
Imports reach_fastrefine, reachind, reachind2, induced_term unchanged.  Deterministic; timings on stderr only.
"""
import sys
import time
from collections import Counter
from itertools import combinations
from pathlib import Path

if not __debug__:
    raise RuntimeError("run with assertions enabled")
HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "upper-marginal-sharp" / "terminal")]
from reach_fastrefine import refine, thresholds, additive_quads
import induced_term as it
from reachind import make_row, replay
from reachind2 import check_row


def coeffs(row):
    """Unshifted A-coefficient and residual of every recorded site; index of each recorded site."""
    sh, labels = row["shift"], row["labels"]
    A = None
    co, idx = {}, {}
    for i, c in enumerate(labels, 1):
        f, g = (v - sh for v in row["rec"][c])
        if A is None:
            A = (-f - 7 ** i) // i
        assert f == -i * A - 7 ** i
        co[f + sh] = (-i, f + i * A)
        co[g + sh] = ((i, g - i * A) if c[0] == "R" else (-i, g + i * A))
        idx[f + sh] = idx[g + sh] = i
    return A, co, idx


def pad_label(row):
    sh, labels = row["shift"], row["labels"]
    out = {}
    for p in row["want_pad"]:
        r = it.rels(*sorted(z - sh for z in p), labels)
        assert len(r) == 1
        out[p] = r[0]
    return out


def classify(row):
    t0 = time.time()
    sh, labels = row["shift"], row["labels"]
    A, co, idx = coeffs(row)
    plab = pad_label(row)
    XP = sorted(row["X"] | {v for p in plab for v in p})
    B = max([abs(z - sh) for z in XP] + [c[1] for c in labels]) + 7 ** len(labels)
    assert all(abs(r) < B for _, r in co.values()) and 4 * B < A, "scale separation"
    # (Z): the X u P pairs carrying a label's value are exactly its completions
    comp = {c: {frozenset(e) for e in combinations(sorted(row["X"]), 2)
                if c in it.rels(*sorted(z - sh for z in e), labels)} | {p for p in plab if plab[p] == c}
            for c in labels}
    for c in labels:
        XPs = set(XP)
        val = {frozenset((y, w)) for y in XP
               for w in ((c[1] + 2 * sh - y,) if c[0] == "R" else (y + c[1], y - c[1])) if w in XPs and w != y}
        assert val == comp[c], "(Z) pair"
    rec = {i: frozenset(row["rec"][c]) for i, c in enumerate(labels, 1)}
    pats, n = Counter(), 0
    Cs = set(row["C"])

    def through(p):
        """Every additive four-set of C containing the pair p = {a, b}, as (frozenset, side split)."""
        a, b = sorted(p)
        found = {}
        for y in row["C"]:
            w = a + b - y                      # a + b = y + w
            if y < w and w in Cs and not {y, w} & {a, b}:
                found[frozenset((a, b, y, w))] = ((a, b), (y, w))
            for w in (y + (b - a), y - (b - a)):   # a + w = b + y  or  b + w = a + y
                if w in Cs and len({a, b, y, w}) == 4:
                    sides = ((a, w), (b, y)) if a + w == b + y else ((b, w), (a, y))
                    found[frozenset((a, b, y, w))] = sides
        return found
    for i, p in rec.items():
        for S, (lhs, rhs) in sorted(through(p).items(), key=lambda t: sorted(t[0])):
            assert sum(lhs) == sum(rhs)
            other = S - p
            js = sorted({idx[v] for v in other if v in idx})
            if not js:
                assert frozenset(other) in comp[labels[i - 1]], "(Z) four-set"
                continue
            n += 1
            assert max(js) > i, "(D): a deeper recorded site"
            # the A-coefficients balance across the two sides (section 2)
            assert sum(co.get(v, (0, 0))[0] for v in lhs) == sum(co.get(v, (0, 0))[0] for v in rhs)
            core = sorted(v - sh for v in other if v not in idx)
            pats[(i, tuple(js), tuple(core))] += 1
    print(f"  A={A} B={B} 4B<A; (Z) pairs: none (X u P pairs of each label's value = its {[len(comp[c]) for c in labels]} completions)")
    print(f"  stray four-sets containing a whole recorded pair: {n}, all type (D):")
    for (i, js, core), k in sorted(pats.items()):
        print(f"    rec(c_{i}) [{labels[i - 1][0]} {labels[i - 1][1]}] + sites of index {list(js)} + core {core}: {k}")
    print(f"    classify {row['name']}: {time.time() - t0:.1f} s", file=sys.stderr, flush=True)
    return pats


def cut(row, keep_Q, tag):
    """Drop pads of the labels outside keep_Q (the last ones, sorted) down to m_c = ell^2 // 3, so that D_c and the
    X-pair loads R - 2 + sum (m_c + 1) (an X-pair carries at most two labels) stay below ell^2 ((Grec), (G2))."""
    sh, labels, T4 = row["shift"], row["labels"], row["ell"] ** 2
    plab = pad_label(row)
    drop = set()
    for i, c in enumerate(labels, 1):
        if i in keep_Q:
            continue
        x = sum(1 for e in combinations(sorted(row["X"]), 2) if c in it.rels(*sorted(z - sh for z in e), labels))
        mine = sorted((p for p in plab if plab[p] == c), key=min)
        k = len(mine) - T4 // 3
        assert k > 0
        drop |= set(mine[-k:])
    gone = {v for p in drop for v in p}
    new = dict(row)
    new["C"] = [v for v in row["C"] if v not in gone]
    new["want_pad"] = row["want_pad"] - drop
    new["name"] = f"{row['name']} {tag}"
    return new


def counterexample(row):
    t0 = time.time()
    sh, labels, ell = row["shift"], row["labels"], row["ell"]
    rec = {i: tuple(sorted(row["rec"][c])) for i, c in enumerate(labels, 1)}
    f1, g1 = row["rec"][labels[0]]
    f2 = row["rec"][labels[1]][0]
    z = f2 + g1 - f1
    assert z in row["X"] and z - sh == 77
    U, adj, F, E, origin, steps, nq = refine(row["C"], row["I"], ell, table="ordinary", check=True)
    plab = pad_label(row)
    want = {frozenset(e) for e in combinations(sorted(row["X"]), 2)
            if labels[0] in it.rels(*sorted(v - sh for v in e), labels)} | {p for p in plab if plab[p] == labels[0]}
    f2_, g2 = row["rec"][labels[1]]
    w = f1 + g2 - g1                       # f_1 + g_2 = g_1 + w
    assert w in row["X"] and w - sh == 40
    odd = {frozenset((f2, z)), frozenset((w, g2))}
    assert steps == 2 and F == list(rec[1]), "one rule-4 Yes, on rec(c_1)"
    assert U == set(row["C"]) - set(F), "nothing removed"
    assert E == want | odd, "edges = completions of c_1 plus the two stray edges"
    for e in odd:
        assert origin[e][0] == "4yes" and tuple(sorted(origin[e][1])) == rec[1]
    print(f"  ordinary: steps={steps} F=rec(c_1) edges={len(E)} = {len(want)} completions of c_1 + 2 stray edges "
          f"{{f_2, 77}} and {{40, g_2}} (unshifted {{{f2 - sh}, {z - sh}}}, {{{w - sh}, {g2 - sh}}}), both tagged 4yes "
          f"by rec(c_1); recorded sites f_2, g_2 of c_2 now have degree {len(adj[f2])}, {len(adj[g2])}")
    print(f"    counterexample ordinary: {time.time() - t0:.1f} s", file=sys.stderr, flush=True)
    # the final table, run fresh on F u U = C (nothing was removed), as in REACHIND
    L = 6
    U2, adj2, F2, E2, origin2, steps2, nq2 = refine(sorted(U | set(F)), row["I"], L, table="final", check=True)
    T = thresholds(L, "final")
    qs = [i for i in rec if set(rec[i]) <= set(F2)]
    odd2 = sorted(sorted(v - sh for v in e) for e in E2 if e not in want and e not in plab
                  and not (e <= row["X"] and it.rels(*sorted(v - sh for v in e), labels)))
    tags = Counter(t[0] for t in origin2.values())
    print(f"  final table (L={L}, T={T}) on F u U = C: steps={steps2} recorded pairs queried={qs} F={len(F2)} "
          f"removed={len(set(row['C']) - U2 - set(F2))} edges={len(E2)} tags={dict(sorted(tags.items()))}")
    print(f"  final-stage edges that are neither G[X] edges nor pads: {odd2}")
    assert steps2 == 2 and qs == [1] and U2 == set(row["C"]) - set(F2)
    assert odd2 == sorted(sorted(v - sh for v in e) for e in odd), "the same two stray edges at the final table"
    print(f"    counterexample final: {time.time() - t0:.1f} s", file=sys.stderr, flush=True)
    return steps2, qs, odd2


def main():
    t0 = time.time()
    print("# REACHIND4 (t-198427c65c): (S1*) on INDUCED_TERM's 7^i hosts; down-closed Q, and a non-down-closed Q")
    for name, a, b, s, labels in it.rows():
        if name != "INDUCED_B":
            continue
        for active in (False, True):
            row = make_row(name, a, b, s, labels, active)
            print(f"{'active' if active else 'published'} {name} F({a},{b}) labels={labels} sites={len(row['C'])}",
                  flush=True)
            classify(row)
        mixed = cut(row, {2, 3, 4}, "Q=c2..c4")
        print(f"active {name}, pads of c_1 cut (Q = c_2..c_4, down-closed, mixed) sites={len(mixed['C'])}", flush=True)
        check_row(mixed)
        bad = cut(row, {1}, "Q=c1")
        print(f"active {name}, pads of c_2..c_4 cut (Q = c_1, not down-closed) sites={len(bad['C'])}", flush=True)
        counterexample(bad)
    print("ALL CHECKS PASSED")
    print(f"done in {time.time() - t0:.0f} s", file=sys.stderr)


if __name__ == "__main__":
    main()

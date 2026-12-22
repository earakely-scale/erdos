"""P8d review fix (MOBTERM §2/§4, founder 62921, cx-brisk-tern 62889): split the edge-free additive four-sets of
U = C minus I on each of the five terminal hosts into X-only, pad-only and mixed (X and pad sites). Pad sites
from different relation classes can form additive four-sets (e.g. k=3 ordinary L=12), so mobterm.build's pads
are not additive only within one class. The script asserts that on these five rows no four-set mixes X with pads,
and that U's maximum pair/vertex loads equal those of X's own four-sets. It prints the pad-only maxima.
Deterministic; run: python3 -B mobterm_split.py"""
from collections import Counter
from itertools import combinations

import ep2
from mobterm import build, relation
from reach_fastrefine import thresholds, additive_quads

try:
    assert False
except AssertionError:
    pass
else:
    raise SystemExit("run without -O")


def maxload(fs):
    pl, vl = Counter(), Counter()
    for q in fs:
        for p in combinations(sorted(q), 2):
            pl[p] += 1
        for v in q:
            vl[v] += 1
    return max(pl.values(), default=0), max(vl.values(), default=0)


print("# MOBTERM split of U's edge-free four-sets: X-only / pad-only / mixed")
for k, table, L in [(3, "final", 7), (5, "final", 7), (3, "ordinary", 12), (5, "ordinary", 26), (7, "final", 8)]:
    _, _, _, _, _, sites, S, Dl, _ = ep2.embed_mobius(k, k, 9, 5, 5, 30, 5)
    X = sorted(sites)
    Xs = set(X)
    delta, D = S[1], Dl[1]
    T4 = thresholds(L, table)[3]
    C, I, rec, pads, cls, shift, dummy = build(X, delta, D, T4, L)
    padE = {frozenset(p) for c in pads for p in pads[c]}

    def edge(a, b):
        if a in Xs and b in Xs:
            return bool(relation(a, b, delta, D))
        return frozenset((a, b)) in padE      # terminal edges outside X are exactly the pad pairs (mobterm.py)

    U = sorted(set(C) - set(I))
    free = [q for q in additive_quads(U) if not any(edge(a, b) for a, b in combinations(q, 2))]
    fX = [q for q in free if all(v in Xs for v in q)]
    fP = [q for q in free if not any(v in Xs for v in q)]
    mixed = len(free) - len(fX) - len(fP)
    assert mixed == 0
    mU, mX, mP = maxload(free), maxload(fX), maxload(fP)
    assert mU == mX
    print(f"k={k} table={table} L={L}: edge-free 4-sets of U={len(free)} = X-only {len(fX)} + pad-only {len(fP)}"
          f" + mixed {mixed}; max pair/vertex load U={mU} = X-only={mX}; pad-only={mP}")
print("ALL CHECKS PASSED")

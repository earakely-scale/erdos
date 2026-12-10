#!/usr/bin/env python3
"""Classify the moduli q > 0 that admit a cap-five carry-free digit basis.

A set D of digits, D a subset of {0, ..., q-1}, is *good for q* (GoodDigits q 5 D
in ErdosSwarm/Erdos28DigitBases.lean) when
  (cover) every r with 0 <= r < q is an ordinary sum d + e with d, e in D, and
  (cap)   for every residue r mod q at most five ordered pairs (d, e) in D x D
          have (d + e) % q == r.  A diagonal pair (d, d) counts once, an
          off-diagonal pair {d, e} counts twice, as (d, e) and (e, d).

Prediction (task t-ffb415d760): the good moduli are exactly 1..23, 25, 27, 28,
and q = 28 has the single good set {0, 1, 2, 4, 5, 8, 10, 17, 22}.

The checker does five independent things, using only the standard library:

1. `is_good` is a brute-force test straight from the definition (all |D|^2
   ordered pairs, no pruning).  It validates the explicit witness table WITNESS.
2. `search(q)` decides 0, 1, ..., q-1 in turn (DFS, "in" before "out") and
   lists *all* good sets for q.  Two prunings, both sound (NOTE.md):
     - cap: cyclic counts only grow when a digit is added, so a residue whose
       count exceeds five stays above five in every extension;
     - cover: after k is decided, whether k is an ordinary sum of two digits is
       final, because both summands of k are at most k.
   No node or time cutoff.  It is run for every q in 1..QMAX = 70.
3. `exhaustive(q)` enumerates all 2^q masks and applies `is_good`; for q up to
   EXHAUSTIVE_MAX it must give the same count as `search(q)`.
4. Every set `search` reports is re-checked with `is_good`.
5. The ordinary-window obstruction at cap five: two independent searches
   over subsets of {0, ..., N} with ordinary sum counts in [1, 5] find that
   N = 69 is feasible (29 witnesses, including the set WITNESS69) and N = 70
   is not.  The same replay gives the Lean cutoffs 6, 13, 56 for caps 2, 3, 4.

For q >= 71 no search is needed: the restriction of a good D to {0, ..., 70}
would be a cap-five window on [0, 70] (NOTE.md; the general step is the Lean
theorem ErdosSwarm.Erdos28Windows.le_of_goodDigits_of_not_feasible), and
section 5 finds no such window.

Run:  python3 -I classify.py > classify.log
Stdout is deterministic (the log is reproduced byte for byte); the elapsed
time goes to stderr.
"""

import sys
import time

CAP = 5
QMAX = 70            # the search covers every q in 1..QMAX
EXHAUSTIVE_MAX = 20  # all 2^q masks for q in 1..EXHAUSTIVE_MAX
EXTRA_MAX = 81       # redundant consistency run for q in QMAX+1..EXTRA_MAX
CUTOFF = 70          # first N with no cap-five window on [0, N]

# One explicit good digit set per good modulus: the first good set in the
# search order (in before out, so the densest prefix first).
WITNESS = {
    1: [0],
    2: [0, 1],
    3: [0, 1, 2],
    4: [0, 1, 2, 3],
    5: [0, 1, 2, 3, 4],
    6: [0, 1, 2, 3, 4],
    7: [0, 1, 2, 3, 4],
    8: [0, 1, 2, 3, 4],
    9: [0, 1, 2, 3, 4, 6],
    10: [0, 1, 2, 3, 4, 6],
    11: [0, 1, 2, 3, 4, 6],
    12: [0, 1, 2, 3, 4, 7],
    13: [0, 1, 2, 3, 4, 6, 8],
    14: [0, 1, 2, 3, 5, 7, 11],
    15: [0, 1, 2, 3, 4, 6, 10],
    16: [0, 1, 2, 3, 4, 7, 11],
    17: [0, 1, 2, 3, 4, 6, 8, 11],
    18: [0, 1, 2, 3, 5, 8, 12],
    19: [0, 1, 2, 3, 4, 7, 11, 14],
    20: [0, 1, 2, 3, 5, 8, 10, 14],
    21: [0, 1, 2, 3, 4, 7, 11, 16],
    22: [0, 1, 2, 4, 6, 7, 13, 14],
    23: [0, 1, 2, 3, 4, 7, 11, 13, 18],
    25: [0, 1, 2, 3, 4, 7, 11, 15, 20],
    27: [0, 1, 2, 3, 7, 9, 11, 14, 17],
    28: [0, 1, 2, 4, 5, 8, 10, 17, 22],
}
DIGITS28 = [0, 1, 2, 4, 5, 8, 10, 17, 22]   # `digits28` in Erdos28RadixTwentyEight.lean

# Cap-five window on [0, 69] (the candidate named in the #28 thread, note 27497).
WITNESS69 = [0, 1, 2, 3, 4, 6, 11, 12, 18, 22, 26, 31, 39, 44, 52, 58, 65]


def cyclic_counts(q, D):
    counts = [0] * q
    for d in D:
        for e in D:
            counts[(d + e) % q] += 1
    return counts


def is_good(q, D):
    """Brute force from the definition."""
    if any(not (0 <= d < q) for d in D) or len(set(D)) != len(D):
        return False
    S = set(D)
    for r in range(q):
        if not any((r - d) in S for d in D):
            return False
    return max(cyclic_counts(q, D)) <= CAP


def search(q):
    """Return (list of all good sets for q, number of DFS nodes)."""
    counts = [0] * q
    digits = []
    inD = [False] * q
    found = []
    nodes = 0

    def covered(k):
        return any(inD[k - d] for d in digits if d <= k)

    def dfs(k):
        nonlocal nodes
        nodes += 1
        if k == q:
            found.append(list(digits))
            return
        # Branch 1: k in D.  New ordered pairs: (k, k) once, (k, d), (d, k).
        touched = [(2 * k) % q]
        counts[(2 * k) % q] += 1
        ok = counts[(2 * k) % q] <= CAP
        if ok:
            for d in digits:
                r = (k + d) % q
                counts[r] += 2
                touched.append(r)
                touched.append(r)
                if counts[r] > CAP:
                    ok = False
                    break
        if ok:
            digits.append(k)
            inD[k] = True
            if covered(k):
                dfs(k + 1)
            digits.pop()
            inD[k] = False
        for r in touched:
            counts[r] -= 1
        # Branch 2: k not in D.  Only the cover test at k can fail.
        if covered(k):
            dfs(k + 1)

    dfs(0)
    return found, nodes


def exhaustive(q):
    total = 0
    for mask in range(1 << q):
        D = [d for d in range(q) if mask >> d & 1]
        if is_good(q, D):
            total += 1
    return total


def ordinary_first_failure(B, nmax):
    """Replay of the Lean `search` (ordinary counts, H = 0): decide 0, 1, ...
    in turn and drop a branch once the ordinary count at the decided k leaves
    [1, B].  Returns (first N with Feasible 0 B N false, nodes), or None if
    some branch survives through nmax.  Every surviving branch through N is a
    witness for Feasible 0 B N, since the count at k depends only on S below k+1."""
    S = []
    inS = [False] * (nmax + 1)
    best = -1
    nodes = 0

    def dfs(k):
        nonlocal best, nodes
        nodes += 1
        best = max(best, k - 1)   # 0..k-1 all passed
        if k > nmax:
            return
        for take in (True, False):
            if take:
                S.append(k)
                inS[k] = True
            c = sum(1 for a in S if a <= k and inS[k - a])
            if 1 <= c <= B:
                dfs(k + 1)
            if take:
                S.pop()
                inS[k] = False

    dfs(0)
    return (None if best >= nmax else best + 1), nodes


def count_windows(B, N):
    """Independent second implementation, on bitmasks: the number of sets
    S, S a subset of {0, ..., N}, with 1 <= #{(a, b) in S^2 : a + b = n} <= B
    for every n <= N.  The count at n is final once 0..n are decided."""
    total = 0

    def rep(mask, n):
        return sum(1 for a in range(n + 1) if mask >> a & 1 and mask >> (n - a) & 1)

    def dfs(k, mask):
        nonlocal total
        if k > N:
            total += 1
            return
        for m in (mask | (1 << k), mask):
            if 1 <= rep(m, k) <= B:
                dfs(k + 1, m)

    dfs(0, 0)
    return total


def ordinary_counts_ok(S, N, B):
    """Feasible 0 B N for the explicit set S, from the definition."""
    T = set(x for x in S if x <= N)
    return all(1 <= sum(1 for a in T if (n - a) in T) <= B for n in range(N + 1))


def main():
    t0 = time.time()
    failures = []

    print("== 1. explicit witnesses (brute force is_good) ==")
    for q in sorted(WITNESS):
        D = WITNESS[q]
        good = is_good(q, D)
        print(f"q={q:2d} D={D} |D|={len(D)} max_cyclic={max(cyclic_counts(q, D))} good={good}")
        if not good:
            failures.append(f"witness q={q}")

    print()
    print(f"== 2. complete DFS for q = 1..{QMAX} (no cutoff), every good set listed ==")
    good_q = []
    search_counts = {}
    all_found = {}
    for q in range(1, QMAX + 1):
        found, nodes = search(q)
        search_counts[q] = len(found)
        all_found[q] = found
        bad = [D for D in found if not is_good(q, D)]
        if bad:
            failures.append(f"search q={q} returned non-good set {bad[0]}")
        if found:
            good_q.append(q)
            if WITNESS.get(q) != found[0]:
                failures.append(f"q={q} first set {found[0]} differs from WITNESS")
            sizes = sorted({len(D) for D in found})
            print(f"q={q:2d} good_sets={len(found):4d} nodes={nodes:6d} sizes={sizes}")
            for D in found:
                print(f"      {D}")
        else:
            print(f"q={q:2d} good_sets=   0 nodes={nodes:6d}")
        sys.stdout.flush()
    print(f"every set listed passes is_good: {not any('non-good' in f for f in failures)}")

    print()
    print(f"== 2b. redundant: the same DFS for q = {QMAX + 1}..{EXTRA_MAX} ==")
    print(f"(already excluded by the window obstruction at {CUTOFF}; a consistency check only)")
    for q in range(QMAX + 1, EXTRA_MAX + 1):
        found, nodes = search(q)
        print(f"q={q:2d} good_sets={len(found):4d} nodes={nodes:6d}")
        if found:
            failures.append(f"redundant q={q} has a good set {found[0]}")

    print()
    print(f"== 3. exhaustive masks for q = 1..{EXHAUSTIVE_MAX} ==")
    for q in range(1, EXHAUSTIVE_MAX + 1):
        ex = exhaustive(q)
        agree = ex == search_counts[q]
        print(f"q={q:2d} masks={1 << q:7d} good={ex:4d} search={search_counts[q]:4d} agree={agree}")
        if not agree:
            failures.append(f"exhaustive q={q}")
        sys.stdout.flush()

    print()
    print("== 4. the radix-28 basis ==")
    uniq = all_found[28] == [DIGITS28]
    print(f"good sets for q=28: {all_found[28]}")
    print(f"exactly one, equal to digits28 {DIGITS28}: {uniq}")
    if not uniq:
        failures.append("q=28 not unique")
    cc = cyclic_counts(28, DIGITS28)
    print(f"cyclic counts mod 28: {cc}")
    print(f"residues with count 5: {[r for r in range(28) if cc[r] == 5]}")

    print()
    print(f"== 5. ordinary-window obstruction at cap {CAP} (computed) ==")
    for B, expect in ((2, 6), (3, 13), (4, 56), (5, CUTOFF)):
        first, nodes = ordinary_first_failure(B, 90)
        src = "this task" if B == 5 else "Lean, Erdos28Windows"
        print(f"cap {B}: first N with Feasible 0 {B} N false = {first} "
              f"(expected {expect}, {src}), nodes={nodes}")
        if first != expect:
            failures.append(f"ordinary search cap {B}")
    n69 = count_windows(CAP, CUTOFF - 1)
    n70 = count_windows(CAP, CUTOFF)
    print(f"bitmask count of cap-5 windows on [0, {CUTOFF - 1}]: {n69}")
    print(f"bitmask count of cap-5 windows on [0, {CUTOFF}]: {n70}")
    if n69 == 0 or n70 != 0:
        failures.append("bitmask window counts")
    w_ok = ordinary_counts_ok(WITNESS69, CUTOFF - 1, CAP)
    print(f"WITNESS69 {WITNESS69} gives Feasible 0 5 69: {w_ok}")
    if not w_ok:
        failures.append("witness69")
    # The restriction step of NOTE.md, run forwards on every good set found:
    # a good D for q is a cap-five window on [0, q-1].
    red_ok = all(ordinary_counts_ok(D, q - 1, CAP)
                 for q in all_found for D in all_found[q])
    print(f"every good D for q (all q <= {QMAX}) gives Feasible 0 5 (q-1): {red_ok}")
    if not red_ok:
        failures.append("restriction on good sets")

    print()
    predicted = list(range(1, 24)) + [25, 27, 28]
    print(f"good moduli in 1..{QMAX}: {good_q}")
    print(f"predicted (1..23, 25, 27, 28): {predicted}")
    if good_q != predicted:
        failures.append("classification differs from prediction")
    if sorted(WITNESS) != good_q:
        failures.append("witness table does not match the good moduli")
    print("good-set counts q=1..15: "
          f"{[search_counts[q] for q in range(1, 16)]}")
    print(f"good-set counts for every good q: "
          f"{ {q: search_counts[q] for q in good_q} }")
    print(f"total good sets, q <= {QMAX}: {sum(search_counts.values())}")
    print(f"largest good modulus in 1..{QMAX}: {max(good_q)}")
    print(f"q >= {CUTOFF + 1}: excluded, no cap-5 window on [0, {CUTOFF}] (section 5, NOTE.md)")
    print()
    if failures:
        print("FAIL:", "; ".join(failures))
        return 1
    print("OK: the good moduli are exactly 1..23, 25, 27, 28; q = 28 has one good set")
    print(f"elapsed {time.time() - t0:.1f} s", file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main())

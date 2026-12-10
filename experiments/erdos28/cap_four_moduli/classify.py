#!/usr/bin/env python3
"""Classify the moduli q > 0 that admit a cap-four carry-free digit basis.

A set D of digits, D a subset of {0, ..., q-1}, is *good for q* when
  (cover) every r with 0 <= r < q is an ordinary sum d + e with d, e in D, and
  (cap)   for every residue r mod q at most four ordered pairs (d, e) in D x D
          have (d + e) % q == r.  A diagonal pair (d, d) counts once, an
          off-diagonal pair {d, e} counts twice, as (d, e) and (e, d).

Prediction (task t-18bc0dd4d3): the good moduli are exactly 1..15 and 19.

The checker does five independent things, using only the standard library:

1. `is_good` is a brute-force test straight from the definition (all |D|^2
   ordered pairs, no pruning).  It validates the explicit witness table WITNESS.
2. `search(q)` decides 0, 1, ..., q-1 in turn (DFS, "in" before "out") and
   counts *all* good sets for q.  Two prunings, both sound:
     - cap: cyclic counts only grow when a digit is added, so a residue whose
       count exceeds four stays above four in every extension;
     - cover: after k is decided, whether k is an ordinary sum of two digits is
       final, because both summands of k are at most k.
   No node or time cutoff.  It is run for every q in 1..56.
3. `exhaustive(q)` enumerates all 2^q masks and applies `is_good`; for q up to
   EXHAUSTIVE_MAX it must give the same count as `search(q)`.
4. Every set `search` reports is re-checked with `is_good`.
5. A Python replay of the Lean window search (ordinary counts from 0) finds
   the first infeasible ends 6, 13, 56 for caps 2, 3, 4, matching the
   kernel-checked values, and re-checks the Lean set witness55 at N = 55.

For q >= 57 no search is needed: see NOTE.md (the restriction of a good D to
{0, ..., 56} would prove Feasible 0 4 56, which the accepted Lean theorem
ErdosSwarm.Erdos28Windows.not_feasible_zero_four_fiftysix refutes).

Run:  python3 -I classify.py > classify.log
Stdout is deterministic (the log is reproduced byte for byte); the elapsed
time goes to stderr.
"""

import sys
import time

QMAX = 56            # the search covers every q in 1..QMAX
EXHAUSTIVE_MAX = 20  # all 2^q masks for q in 1..EXHAUSTIVE_MAX
EXTRA_MAX = 64      # redundant consistency run for q in QMAX+1..EXTRA_MAX
CAP = 4

# One explicit good digit set per predicted good modulus.  q = 19 is the set
# named in t-b682fd5aac.  The others are the lexicographically first good set
# in the search order (in before out, so the densest prefix first).
WITNESS = {
    1: [0],
    2: [0, 1],
    3: [0, 1, 2],
    4: [0, 1, 2, 3],
    5: [0, 1, 2, 3],
    6: [0, 1, 2, 3],
    7: [0, 1, 2, 3],
    8: [0, 1, 2, 3, 5],
    9: [0, 1, 2, 3, 5],
    10: [0, 1, 2, 3, 6],
    11: [0, 1, 2, 4, 5, 7],
    12: [0, 1, 2, 3, 5, 8],
    13: [0, 1, 2, 4, 5, 7],
    14: [0, 1, 2, 4, 6, 9],
    15: [0, 1, 2, 5, 6, 8],
    19: [0, 1, 3, 4, 8, 10, 14],
}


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
    print(f"== 2. complete DFS for q = 1..{QMAX} (no cutoff) ==")
    good_q = []
    search_counts = {}
    for q in range(1, QMAX + 1):
        found, nodes = search(q)
        search_counts[q] = len(found)
        bad = [D for D in found if not is_good(q, D)]
        if bad:
            failures.append(f"search q={q} returned non-good set {bad[0]}")
        if found:
            good_q.append(q)
            if q in WITNESS and WITNESS[q] != found[0]:
                print(f"  note: q={q} first set found {found[0]} differs from table")
            sizes = sorted({len(D) for D in found})
            print(f"q={q:2d} good_sets={len(found):5d} nodes={nodes:9d} sizes={sizes}")
            for D in found:
                print(f"      {D}")
        else:
            print(f"q={q:2d} good_sets=    0 nodes={nodes:9d}")
        sys.stdout.flush()

    print()
    print(f"== 2b. redundant: the same DFS for q = {QMAX + 1}..{EXTRA_MAX} ==")
    print("(already excluded on paper + Lean, see NOTE.md; a consistency check only)")
    for q in range(QMAX + 1, EXTRA_MAX + 1):
        found, nodes = search(q)
        print(f"q={q:2d} good_sets={len(found):5d} nodes={nodes:9d}")
        if found:
            failures.append(f"redundant q={q} has a good set {found[0]}")

    print()
    print(f"== 3. exhaustive masks for q = 1..{EXHAUSTIVE_MAX} ==")
    for q in range(1, EXHAUSTIVE_MAX + 1):
        ex = exhaustive(q)
        agree = ex == search_counts[q]
        print(f"q={q:2d} masks={1 << q:7d} good={ex:5d} search={search_counts[q]:5d} agree={agree}")
        if not agree:
            failures.append(f"exhaustive q={q}")
        sys.stdout.flush()

    print()
    print("== 4. cross-check of the Lean cap-four obstruction (computed) ==")
    for B, expect in ((2, 6), (3, 13), (4, 56)):
        first, nodes = ordinary_first_failure(B, 80)
        print(f"cap {B}: first N with Feasible 0 {B} N false = {first} "
              f"(Lean docstring: {expect}), nodes={nodes}")
        if first != expect:
            failures.append(f"ordinary search cap {B}")
    witness55 = [0, 1, 2, 4, 5, 7, 11, 16, 19, 24, 32, 40, 45, 53]
    w_ok = ordinary_counts_ok(witness55, 55, 4)
    print(f"Lean witness55 {witness55} gives Feasible 0 4 55: {w_ok}")
    if not w_ok:
        failures.append("witness55")
    # The reduction of NOTE.md, run forwards on the good sets found: the
    # restriction of a good D for q to {0..q-1} gives Feasible 0 4 (q-1).
    red_ok = all(ordinary_counts_ok(WITNESS[q], q - 1, 4) for q in WITNESS)
    print(f"every witness D for q gives Feasible 0 4 (q-1): {red_ok}")
    if not red_ok:
        failures.append("reduction on witnesses")

    print()
    predicted = list(range(1, 16)) + [19]
    print(f"good moduli in 1..{QMAX}: {good_q}")
    print(f"predicted (1..15 and 19): {predicted}")
    if good_q != predicted:
        failures.append("classification differs from prediction")
    if sorted(WITNESS) != good_q:
        failures.append("witness table does not match the good moduli")
    print(f"largest good modulus in 1..{QMAX}: {max(good_q)}")
    print("q >= 57: excluded by not_feasible_zero_four_fiftysix (see NOTE.md)")
    print()
    if failures:
        print("FAIL:", "; ".join(failures))
        return 1
    print("OK: the good moduli are exactly 1..15 and 19")
    print(f"elapsed {time.time() - t0:.1f} s", file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main())

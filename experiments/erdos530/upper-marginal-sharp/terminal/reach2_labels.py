"""REACH2.md: no one-row S1 labelling by two marked pairs exists for a modulus 14 <= q <= 24 (exhaustive search).

A labelling puts the 9 S1 sites and 4 marks a<b, c<d at distinct residues in [1, q], with the marks Sidon, such that
"x + y in {a + b, c + d} or |x - y| in {b - a, d - c}" is exactly S1's adjacency on the 9 core sites, and leaves at
least one residue of [1, q] free for the seed class. S1 is the 7-cycle with two vertices at distance two replaced by
adjacent twins (each twin keeps both cycle neighbours). REACH.md's labelling (q = 25, pairs (4,6), (12,16)) is the
first one: below q = 14 the 13 sites and a seed residue do not fit.

Usage: python3 -B reach2_labels.py > reach2_labels.log   (stdlib only; a few minutes; timings go to stderr)
"""
import sys
import time
from itertools import combinations

if not __debug__: raise RuntimeError("run with assertions enabled")

SIZES = (1, 1, 1, 2, 1, 2, 1)          # the 7-cycle positions 3 and 5 (distance two) doubled
V = [(f, i) for f, s in enumerate(SIZES) for i in range(s)]
ADJ = [[a != b and (a[0] == b[0] or (a[0] - b[0]) % 7 in (1, 6)) for b in V] for a in V]
assert sum(map(sum, ADJ)) == 2 * 13    # S1 has 13 edges


def is_sidon(S):
    s = [a + b for a, b in combinations(sorted(S), 2)] + [2 * a for a in S]
    return len(s) == len(set(s))


def find_s1(cands, nb):
    """An injective map of S1's 9 vertices into cands, adjacency given by the bitmasks nb, or None."""
    def bt(k, used):
        if k == 9:
            return list(used)
        for x in cands:
            if x not in used and all(((nb[x] >> used[i]) & 1) == ADJ[k][i] for i in range(k)):
                used.append(x)
                r = bt(k + 1, used)
                if r:
                    return r
                used.pop()
        return None
    return bt(0, [])


def search(q):
    for (a, b), (c, d) in combinations(list(combinations(range(1, q + 1), 2)), 2):
        marks = {a, b, c, d}
        if len(marks) < 4 or not is_sidon(marks):
            continue
        S, D = (a + b, c + d), (b - a, d - c)
        cands = [x for x in range(1, q + 1) if x not in marks]
        if len(cands) < 10:                # 9 core sites + at least one free seed residue
            continue
        nb = {x: sum(1 << y for y in cands if y != x and (x + y in S or abs(x - y) in D)) for x in cands}
        core = find_s1(cands, nb)
        if core:
            return (a, b), (c, d), core
    return None


def main():
    # sanity: REACH's labelling is found by the same adjacency test at q = 25
    S, D, core = (4 + 6, 12 + 16), (6 - 4, 16 - 12), [25, 21, 1, 5, 11, 13, 17, 3, 9]
    nb = {x: sum(1 << y for y in core if y != x and (x + y in S or abs(x - y) in D)) for x in core}
    assert sum(bin(m).count("1") for m in nb.values()) == 2 * 13 and find_s1(core, nb)   # 13 edges, a copy of S1
    assert is_sidon({4, 6, 12, 16})
    print("REACH labelling q=25 (4,6) (12,16) core (25,21,1,5,11,13,17,3,9): S1 adjacency confirmed")
    for q in range(14, 25):
        t0 = time.process_time()
        r = search(q)
        print(f"q={q}: {'labelling ' + str(r) if r else 'no labelling'}", flush=True)
        print(f"time q={q}: {time.process_time() - t0:.1f}s", file=sys.stderr)


if __name__ == "__main__":
    main()

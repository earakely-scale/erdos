"""MOBTERM_LK23 (Erdős #530, BOUND P9bh, t-1a3abd95cf): tau_nhp(F) >= 9 for the L = 10 final graph F of
MOBTERM_LK16/LK20, by an exact branch-and-bound over the 42 certified atoms of MOBTERM_LK20.

  1. ATOMS is imported from mobterm_lk20 (unchanged); LK20 certifies each F[A] not h-perfect (certify_exact).
     [paper proof] every T with F - T h-perfect meets every atom (LK20 section 2), so tau_nhp(F) >= h, where
     h is the least size of a vertex set meeting all 42 atoms.
  2. [exact computation] bb(alive, forb, k) decides whether some S, disjoint from forb, with |S| <= k meets every
     atom in alive.  Integers / bit masks only; no LP or MILP solver.  Pruning rules (each sound, see the note):
       - an alive atom with every vertex forbidden: no such S;
       - k vertex-disjoint (after removing forb) alive atoms with more than k of them: no such S;
       - branch: pick an alive atom A, list its non-forbidden vertices v1 < ... < vr; S contains a first one vi,
         so try S ∋ vi with v1..v(i-1) forbidden, for i = 1..r (complete case split).
     The script asserts bb(all, {}, 8) is False (no hitting set of size <= 8), so h >= 9, and checks an explicit
     hitting set of size 9 (found by bb(all, {}, 9)), so h = 9.
Run: python3 -IB mobterm_lk23.py > mobterm_lk23.log (timing on stderr).
"""
import resource
import sys
import time
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "terminal-census")]

import mobterm_lk20 as lk20     # noqa: E402

assert __debug__, "run without -O"


def popcount(m):
    return bin(m).count("1")


class BB:
    def __init__(self, masks):
        self.masks = masks
        self.nodes = 0
        self.prune_empty = 0
        self.prune_pack = 0

    def pack(self, alive, forb):
        """Greedy pairwise-disjoint subfamily of {A - forb : A alive}, smallest first; None if one is empty."""
        used = 0
        c = 0
        for m in sorted((a & ~forb for a in alive), key=lambda m: (popcount(m), m)):
            if m == 0:
                return None
            if m & used == 0:
                used |= m
                c += 1
        return c

    def run(self, alive, forb, k, chosen):
        """Return a hitting set (list of bits) of the atoms in alive, disjoint from forb, of size <= k, or None."""
        self.nodes += 1
        if not alive:
            return chosen
        if k == 0:
            return None
        p = self.pack(alive, forb)
        if p is None:
            self.prune_empty += 1
            return None
        if p > k:
            self.prune_pack += 1
            return None
        A = min(alive, key=lambda m: (popcount(m & ~forb), m))
        cand = A & ~forb
        f = forb
        while cand:
            b = cand & -cand
            cand ^= b
            got = self.run([a for a in alive if not a & b], f, k - 1, chosen + [b])
            if got is not None:
                return got
            f |= b
        return None


def main():
    t0 = time.time()
    ATOMS = lk20.ATOMS
    assert len(ATOMS) == 42 and len({frozenset(A) for A in ATOMS}) == 42
    V = sorted({v for A in ATOMS for v in A})
    bit = {v: 1 << i for i, v in enumerate(V)}
    masks = [sum(bit[v] for v in A) for A in ATOMS]
    print(f"ATOMS: {len(ATOMS)} atoms of MOBTERM_LK20 (imported), sizes {min(map(len, ATOMS))}..{max(map(len, ATOMS))}, "
          f"union {len(V)} vertices")
    y = {j: Fraction(q) for j, q in lk20.Y.items()}
    print(f"   LK20 fractional packing total {sum(y.values())} < 8, so LP duality alone gives only tau >= 8")

    for k in range(1, 9):
        bb = BB(masks)
        assert bb.run(masks, 0, k, []) is None
        print(f"k = {k}: no hitting set of size <= {k}  (nodes {bb.nodes}, pruned empty {bb.prune_empty}, "
              f"pruned packing {bb.prune_pack})")
    print(f"   [{time.time() - t0:.1f} s] k <= 8 refuted", file=sys.stderr, flush=True)

    bb = BB(masks)
    got = bb.run(masks, 0, 9, [])
    assert got is not None
    inv = {b: v for v, b in bit.items()}
    S = sorted(inv[b] for b in got)
    assert len(set(S)) == 9 and all(set(A) & set(S) for A in ATOMS)
    print(f"k = 9: hitting set found (nodes {bb.nodes}) and checked to meet all 42 atoms: S = {S}")
    print("   => the hitting number of the 42-atom family is exactly 9   [exact computation]")
    print("   => tau_nhp(F) >= 9   [exact computation + paper proof]  (LK20: 8 <= tau_nhp(F) <= 90)")
    print("SUMMARY: 9 <= tau_nhp(F) <= 90; the 42 atoms cannot give more than 9 (S above meets them all)")
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print(f"time {time.time() - t0:.1f} s, peak RSS {rss} KiB", file=sys.stderr)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()

"""I-quadruple loads of the Möbius host sites under a dense Sidon target (REACHDENSE.md).

Run python3 -B reachdense.py in this directory.
"""
import random
from itertools import combinations
from math import isqrt

import numpy as np

import reachmob
from reach_fastrefine import thresholds

if not __debug__:
    raise RuntimeError("run with assertions enabled")


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


class ErdosTuran:
    """I = {2pk + (k^2 mod p) + 1 : 0 <= k < p}, a Sidon set in [1, 2p^2]."""

    def __init__(self, p):
        assert is_prime(p) and p > 2
        self.p = p
        k = np.arange(p, dtype=np.int64)
        self.elems = 2 * p * k + (k * k % p) + 1
        self.members = None
        root = np.full(p, -1, dtype=np.int64)
        root[(k * k) % p] = k  # some square root of every quadratic residue
        self.root = root
        self.inv2 = (p + 1) // 2

    def psi(self, x):
        """#{a in I : x + a = b + c for some b != c in I}, i.e. additive four-sets {x,a,b,c} inside {x} + I."""
        p = self.p
        s0 = (x - 2) + self.elems  # (b - 1) + (c - 1) = x + a - 2, with a = self.elems
        S, r = np.divmod(s0, 2 * p)
        disc = (2 * r - S * S) % p  # (i - j)^2 = 2r - S^2 (mod p), from i + j = S, i^2 + j^2 = r (mod p)
        sq = self.root[disc]
        ok = (sq > 0)  # disc = 0 gives i = j mod p; with |i - j| < p that is i = j, excluded
        imod = ((S + sq) * self.inv2) % p
        lo = np.maximum(0, S - p + 1)
        hi = np.minimum(p - 1, S)
        i = lo + (imod - lo) % p
        ok &= (i <= hi)
        j = S - i
        ok &= (i != j) & ((i * i) % p + (j * j) % p == r)
        # the other root gives the same unordered pair {i, j} with i and j swapped
        count = int(ok.sum())
        if self.members is None:
            self.members = set(self.elems.tolist())
        assert x not in self.members
        return count


def brute_check(p):
    et = ErdosTuran(p)
    I = sorted(et.elems.tolist())
    sums = {}
    for b, c in combinations(I, 2):
        assert b + c not in sums  # Sidon
        sums[b + c] = (b, c)
    for x in range(1, 2 * p * p + 3 * p):
        if x in et.elems:
            continue
        want = sum(1 for a in I if x + a in sums)
        assert et.psi(x) == want, (p, x)


def main():
    for p in (5, 7, 13):
        brute_check(p)
    print("formula for psi matches brute force on Erdos-Turan sets p = 5, 7, 13 (every x off I)")
    for active in (True, False):
        C, I, X, expected, ell, L = reachmob.make_row(3, active)
        M = ell**8
        m = ell**4
        p = isqrt(M // 2)
        while not is_prime(p):
            p -= 1
        assert 2 * p * p <= M
        et = ErdosTuran(p)
        host = set(C)
        common = host & set(et.elems.tolist())
        assert common == {1} and 1 in I  # the unique common site is a mark, not a pad or core site
        overlap = len(common)
        assert not set(X) & set(et.elems.tolist())
        n_C = len(host) + p - overlap
        if active:
            # The mark pair (1, 120) already carries T4 four-sets in the host alone. Against I_ET this pair
            # takes 4no (120 is not in I_ET, see common == {1} above): an edge, no record. Count only.
            a, b = 1, 120
            assert a in I and b in I
            quads = set()
            for y in host - {a, b}:
                for z in (a + b - y, y - (b - a), y + (b - a)):
                    if z in host and z not in (a, b, y):
                        quads.add(frozenset((y, z)))
            T4 = thresholds(ell, "ordinary")[3]
            assert len(quads) >= T4
            print(f"  mark pair (1,120): {len(quads)} additive four-sets inside the host alone, ordinary T4={T4}")
        X = sorted(X)
        psiX = [et.psi(x) for x in X]
        rng = random.Random(530)
        sample = []
        while len(sample) < 1000:
            x = rng.randrange(1, M + 1)
            if x not in et.members:
                sample.append(et.psi(x))
        print(f"{'active' if active else 'published'} k=3 M={M} m={m} (ell,L)=({ell},{L}) "
              f"|I_ET|=p={p} density p/m={p / m:.4f} |host & I_ET|={overlap} |C|=|host u I_ET|={n_C}")
        print(f"  psi on the {len(X)} core sites: min={min(psiX)} median={sorted(psiX)[len(X) // 2]} max={max(psiX)}")
        print(f"  psi on 1000 random sites of [1,M] off I_ET: min={min(sample)} "
              f"median={sorted(sample)[500]} max={max(sample)}")
        for table, level in (("ordinary", ell), ("final", L)):
            T1, T2, T3, T4, T5 = thresholds(level, table)
            Fmax = 12 * n_C // level
            allowance = T5 + 15 * Fmax + 3 * T1 - 4
            excluded = sum(v > allowance for v in psiX)
            print(f"  {table}: T1={T1} T3={T3} T5={T5} |F|<={Fmax} survival allowance "
                  f"T5+15|F|+3T1-4={allowance}; core sites with psi above it: {excluded}; "
                  f"above T5 alone: {sum(v >= T5 for v in psiX)}")
            # Local form of the lemma: a surviving x needs r_x >= (psi - T5 - 3T1 + 4)/15 recorded points of I on its I-quads.
            need = [max(0, -(-(v - T5 - 3 * T1 + 4) // 15)) for v in psiX]
            print(f"  {table}: local records r_x needed for a core site to survive: min={min(need)} max={max(need)}")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()

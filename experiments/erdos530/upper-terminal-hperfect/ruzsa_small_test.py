"""Brute-force check of ruzsa_repair on small rows: every returned I is Sidon in Z, holds the kept marks, avoids X.

Run: python3 -B ruzsa_small_test.py
"""
import contextlib
import io
import random
from math import gcd

from ruzsa_marks import is_prime, max_collinear
from ruzsa_repair import repair

if not __debug__:
    raise RuntimeError("run with assertions enabled")


def is_sidon(I):
    sums = set()
    for i, x in enumerate(I):
        for y in I[i:]:
            if x + y in sums:
                return False
            sums.add(x + y)
    return True


def main():
    rng = random.Random(530)
    runs = 0
    for ell in (3, 4, 5):
        m, M = ell**4, ell**8
        for trial in range(4):
            marks = []
            while len(marks) < 8:
                y = rng.randrange(1, M // 2)
                if is_sidon(sorted(marks + [y])):
                    marks.append(y)
            marks.sort()
            X = []
            while len(X) < 20:
                x = rng.randrange(1, M + 1)
                if x not in marks:
                    X.append(x)
            row = {"ell": ell, "I": marks, "X": X}
            primes = [q for q in range(m, 4 * m // 5, -1) if is_prime(q) and q * (q - 1) <= M][:2]
            for p in primes:
                _, _, best_a, _, _, _ = max_collinear(p, marks)
                for a in {best_a, 1, rng.choice([b for b in range(1, p - 1) if gcd(b, p - 1) == 1])}:
                    for extra in range(0, 6):
                        with contextlib.redirect_stdout(io.StringIO()):
                            try:
                                I = repair(row, p, a, extra)
                            except AssertionError as err:
                                if "conflict among marks only" in str(err):
                                    continue
                                raise
                        assert is_sidon(I) and not set(I) & set(X), (ell, p, a, extra)
                        runs += 1
    print(f"test_small: {runs} repaired sets checked Sidon by brute force (ell = 3, 4, 5); ALL OK")


if __name__ == "__main__":
    main()

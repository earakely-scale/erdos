"""All systems (A, X, Y) in Z_N with (i) and the exact tiling (T), 0 in A, for small N, and the chain of
inequalities in the proof of Theorem E (NOTES.md, section 3a) on each of them.

Standard library only; floating point for the Fourier side.  From the repository root:
    python3 -IB experiments/erdos530/upper-block-34/three-type/tilings_i.py [NMAX=26]

(T): the |A|(2|X|+|Y|) differences x-a, y-a, a-x are distinct and fill Z_N, and X, Y are disjoint.
(i): A, X, Y are Sidon with pairwise disjoint difference sets.  Conditions (ii)-(iv) are NOT imposed.
Size triples whose search space exceeds 400,000 pairs (A, X) are skipped and listed.
"""
import cmath
import sys
from itertools import combinations
from math import comb
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from sidon_zeros import zmax  # noqa: E402

GAMMA2 = (3 + 5 ** 0.5) / 2


def dset(S, N):
    """The set of differences s - s', s != s', or None if two of them coincide (S not Sidon)."""
    out = set()
    for a in S:
        for b in S:
            if a != b:
                d = (a - b) % N
                if d in out:
                    return None
                out.add(d)
    return out


def tr(S, j, N):
    return sum(cmath.exp(2j * cmath.pi * j * s / N) for s in S)


def main():
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 26
    tot = bad = 0
    rows = []
    skipped = []
    for N in range(6, nmax + 1):
        for a in range(2, N):
            if N % a:
                continue
            q = N // a                              # 2|X| + |Y| = q
            for x in range(1, q // 2 + 1):
                y = q - 2 * x
                if y < 1:
                    continue
                if a * (a - 1) + x * (x - 1) + y * (y - 1) > N - 1:
                    continue                        # (i) impossible by counting
                if comb(N - 1, a - 1) * comb(N, x) > 400000:
                    skipped.append((N, a, x, y))
                    continue
                found = 0
                for Ar in combinations(range(1, N), a - 1):
                    A = (0,) + Ar
                    DA = dset(A, N)
                    if DA is None:
                        continue
                    for X in combinations(range(N), x):
                        DX = dset(X, N)
                        if DX is None or DX & DA:
                            continue
                        cov = [(u - v) % N for u in X for v in A] + [(v - u) % N for u in X for v in A]
                        if len(set(cov)) != len(cov):
                            continue
                        rest = set(range(N)) - set(cov)
                        cand = [c for c in range(N) if c not in X and all((c - v) % N in rest for v in A)]
                        for Y in combinations(cand, y):
                            cy = [(u - v) % N for u in Y for v in A]
                            if len(set(cy)) != len(cy):
                                continue            # then Y - A = rest, since |Y||A| = |rest|
                            DY = dset(Y, N)
                            if DY is None or DY & DA or DY & DX:
                                continue
                            found += 1
                            tot += 1
                            E = N - 1 - len(DA) - len(DX) - len(DY)
                            B = a + x + y - 1 + E
                            W = list(X) + list(Y)
                            zeros = 0
                            lhs = 0.0
                            for j in range(1, N):
                                if abs(tr(A, j, N)) < 1e-9:
                                    zeros += 1
                                    F = abs(tr(W, j, N)) ** 2 - abs(tr(X, j, N)) ** 2
                                    lhs += F * F
                                    if abs(F) > GAMMA2 ** 0.5 * B + 1e-9:
                                        bad += 1    # | |w^|^2 - |x^|^2 | <= gamma B
                            low = N * (y - y / a) ** 2
                            if lhs < low - 1e-6:
                                bad += 1            # Proposition 2, (2)
                            if zeros > zmax(N, a):
                                bad += 1            # Lemma Z
                            if low > zmax(N, a) * GAMMA2 * B * B + 1e-6:
                                bad += 1            # the inequality of Theorem E
                if found:
                    rows.append((N, a, x, y, found))
    print(f"systems with (i) and (T) in Z_N, 6 <= N <= {nmax}, 0 in A: {tot}; "
          f"violations of the chain of Theorem E: {bad}")
    print(f"size triples (N, |A|, |X|, |Y|) skipped as too large: {skipped}")
    for r in rows:
        print("  N=%d sizes (%d,%d,%d): %d systems" % r)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())

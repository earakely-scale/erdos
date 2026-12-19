"""Disjoint-difference six-site rulers for DENSITY4_RANDOM (Erdős #530, BOUND part P6d).

For k = 1..KMAX build k rulers D_1..D_k, each {0 = d_0 < ... } with 6 sites, Sidon with doubles
(its 21 sums a+b, a <= b, are distinct; equivalently its 15 positive differences are distinct),
and the 15k positive differences of all rulers pairwise disjoint. S_k is the largest site.

* greedy: rulers one after another, sites one at a time, each the smallest e >= 1 that keeps the
  conditions (DENSITY4_PROOF.md, Lemma 1, proves S_k <= 150k - 34 for this procedure);
(density4_random.draw_labels, the script's own random draw, is not rerun here: from k = 10 on it
takes over 100 s per ruler; see DENSITY4_PROOF.md.)

Since the greedy for k rulers extends the greedy for k - 1, one run of k = KMAX gives every row.
Output is deterministic; times go to stderr. Run: python3 density4_rulers.py > density4_rulers.log
"""
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import sys
import time
if not __debug__: raise RuntimeError("run with assertions enabled")

HERE = Path(__file__).resolve().parent
KMAX = 200


def diffs(D):
    return {abs(a - b) for a, b in combinations(D, 2)}


def check(rulers):
    """Every ruler: 6 sites, 0 in it, Sidon with doubles; all 15k differences pairwise distinct."""
    alld = []
    for D in rulers:
        assert len(D) == 6 and min(D) == 0
        assert len({a + b for a in D for b in D}) == 21
        alld += [abs(a - b) for a, b in combinations(D, 2)]
    assert len(alld) == len(set(alld)) == 15 * len(rulers)


def greedy(kmax):
    used, rulers = set(), []
    for _ in range(kmax):
        D, own = [0], set()
        while len(D) < 6:
            e = 1
            while True:
                if e not in D:
                    new = [abs(e - x) for x in D]
                    if (len(set(new)) == len(new) and not any(d in used or d in own
                                                              for d in new)):
                        break
                e += 1
            D.append(e)
            own |= set(new)
        D.sort()
        used |= own
        rulers.append(D)
        yield D


def main():
    t0 = time.time()
    rulers, Smax, worst = [], 0, Fraction(0)
    print("# greedy: k, ruler D_k, S_k = max site over rulers 1..k, S_k/k")
    for k, D in enumerate(greedy(KMAX), 1):
        rulers.append(D)
        Smax = max(Smax, D[-1])
        assert Smax <= 150 * k - 34          # Lemma 1
        assert Smax >= 15 * k                # 15k distinct positive differences in [1, S_k]
        worst = max(worst, Fraction(Smax, k))
        print(k, D, Smax, f"{Smax / k:.3f}")
    check(rulers)
    print(f"# greedy max S_k/k over k=1..{KMAX}: {worst} = {float(worst):.3f}")
    print(f"# greedy S_k/k at k={KMAX}: {Smax / KMAX:.3f}")
    print(f"# per-ruler maxima D_j[-1] at k={KMAX}, sorted as D_(1) <= D_(2) <= ...")
    srt = sorted(D[-1] for D in rulers)
    print("# min over i of D_(i)[-1]/(15 i):", f"{min(s / (15 * i) for i, s in enumerate(srt, 1)):.3f}")
    print("# sum_j 1/(2 D_j[-1] + 1):", f"{sum(1 / (2 * s + 1) for s in srt):.4f}")
    sys.stderr.write(f"greedy {time.time() - t0:.1f}s\n")


if __name__ == "__main__":
    main()

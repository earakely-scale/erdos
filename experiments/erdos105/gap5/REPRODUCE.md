# Independent check of the height ≤ 1 claims (Erdős #105, gap 5)

`indep_check.py` re-derives the height ≤ 1 results of `README.md` from the README's definitions alone. It does
not import or call `search.c` or any other script in this folder. It is Python standard library only and uses
exact integer arithmetic (homogeneous coordinates in ℝP²). It reads the `FOUND:` lines of three committed logs as
input data. **This is computation, not a proof, and nothing here is Lean-checked.**

## Command

From the repository root (any working directory works, since the logs are found relative to the script):

```
python3 -I experiments/erdos105/gap5/indep_check.py           # default run, about 11 s
python3 -I experiments/erdos105/gap5/indep_check.py --naive   # adds a second, unbounded solver, about 50 s
```

Runtime: 10.9–12.4 s wall time on one core (Python 3.12.3, 4-core host at load about 3, 2026-12-14). With
`--naive`, 49.8 s. The script refuses to run under `python3 -O` (its checks are `assert`s), and it rejects any
other argument.

## Method

- **Pool.** All 13 projective points (x, y, z) ≠ 0 with max(|x|, |y|, |z|) ≤ 1, gcd 1, first nonzero
  coordinate positive.
- **Exact minimum cover.** For a set A, the lines of A are the lines through two of its points. A point of B lies
  on two or more lines of A only if it is the intersection of two of them that is not in A. Otherwise it lies on
  exactly one line (a "private" point, always available). So min|B| is a minimum set cover of the lines of A by
  the sets {lines through X} (X such an intersection point) and the singletons {l}. `min_cover` finds it by
  iterative deepening over the budget b = 0, 1, …, 8. It branches on the uncovered line with the fewest candidate
  points and bounds by ⌈#uncovered / largest coverage of one candidate⌉. A private point is used only on a line with
  no intersection candidate, because any intersection point on that line covers a superset.
- **Every subset** of the pool with 8 to 13 points (2,380 sets) gets its exact min|B|, or "> 8". A set is *valid for
  NA/NB* when |A| = NA, A is not collinear, and min|B| ≤ NB.
- **Explicit B.** For every valid set (and for each closure configuration), the cover is turned into explicit
  points. A private point is the first point P + tQ (t = 0, 1, …) on its line that is not in A, not in B and on no
  other line of A. `check_B` then re-checks from scratch: B has distinct points, at most NB of them, is disjoint from
  A, A is not collinear, and every line through two points of A contains a point of B.
- **Orbits.** The 24 projective maps given by signed permutations of the coordinates (48 signed permutations,
  with g and −g giving the same map).
- **`--naive`.** A second decision procedure `naive_le`, which branches on the lowest uncovered line and tries every
  intersection point on it and a private point, with no bound and no dominance rule. For every NA/NB in the table
  it must give exactly the same set of valid subsets.
- **Closure test.** C is the first `FOUND:` set of `logs/h1_10_6.log` and of `logs/control_h2_10_6.log`. The
  candidates are the intersection points of two lines of C outside C. For k = 1, 2 the script tests every
  A = C ∪ S (S a k-set of candidates) for min|B| ≤ |A| − 5.

## Output (default run)

```
pool height<=1: 13 points
  (0,0,1) (0,1,-1) (0,1,0) (0,1,1) (1,-1,-1) (1,-1,0) (1,-1,1) (1,0,-1) (1,0,0) (1,0,1) (1,1,-1) (1,1,0) (1,1,1)
NA  8: 1287 subsets, min|B| histogram {6: 648, 7: 576, 8: 63}
NA  9:  715 subsets, min|B| histogram {6: 112, 7: 396, 8: 203, '>8': 4}
NA 10:  286 subsets, min|B| histogram {6: 4, 7: 36, 8: 233, '>8': 13}
NA 11:   78 subsets, min|B| histogram {8: 57, '>8': 21}
NA 12:   13 subsets, min|B| histogram {8: 6, '>8': 7}
NA 13:    1 subsets, min|B| histogram {'>8': 1}
NA/NB 8/3: valid 0 (each with an explicit B re-checked)
NA/NB 9/4: valid 0 (each with an explicit B re-checked)
NA/NB 9/6: valid 112 (each with an explicit B re-checked)
NA/NB 10/5: valid 0 (each with an explicit B re-checked)
NA/NB 10/6: valid 4 (each with an explicit B re-checked)
NA/NB 11/6: valid 0 (each with an explicit B re-checked)
NA/NB 12/7: valid 0 (each with an explicit B re-checked)
NA/NB 13/8: valid 0 (each with an explicit B re-checked)
9/6 orbits under the 24 signed permutations: sizes [4, 12, 12, 12, 12, 12, 24, 24] sum 112
10/6: the 4 valid sets form one orbit: True
  10/6 set (0,0,1) (0,1,-1) (0,1,0) (1,-1,-1) (1,-1,0) (1,-1,1) (1,0,0) (1,0,1) (1,1,-1) (1,1,1)
  10/6 set (0,0,1) (0,1,-1) (0,1,0) (1,-1,-1) (1,-1,1) (1,0,-1) (1,0,0) (1,1,-1) (1,1,0) (1,1,1)
  10/6 set (0,0,1) (0,1,0) (0,1,1) (1,-1,-1) (1,-1,0) (1,-1,1) (1,0,-1) (1,0,0) (1,1,-1) (1,1,1)
  10/6 set (0,0,1) (0,1,0) (0,1,1) (1,-1,-1) (1,-1,1) (1,0,0) (1,0,1) (1,1,-1) (1,1,0) (1,1,1)
9/6 vs logs/h1_9_6_nosym.log (112 FOUND sets): exact set equality True
10/6: the 1 FOUND set(s) of logs/h1_10_6.log are among the 4: True
gap 5 on height<=1: 0 valid for 8/3, 9/4, 10/5, 11/6, 12/7, 13/8
subset phase: 7.2 s
closure h1_10_6.log: |C| 10, lines 18, intersection points outside C 45, min|B|(C) = 6
  k 1 (|A| 11, NB 6): checked 45 hits 0
  k 2 (|A| 12, NB 7): checked 990 hits 0
  1.8 s
closure control_h2_10_6.log: |C| 10, lines 18, intersection points outside C 45, min|B|(C) = 6
  k 1 (|A| 11, NB 6): checked 45 hits 0
  k 2 (|A| 12, NB 7): checked 990 hits 0
  1.9 s
total 10.9 s
```

With `--naive`, each `NA/NB` line is followed by `--naive: unbounded solver gives the same N sets` (N = 0, 0,
112, 0, 4, 0, 0, 0), and the total is 49.8 s.

## What this confirms

| README claim | where | independent result |
|---|---|---|
| height ≤ 1 has 13 points | line 22 | 13 points, listed above |
| no gap 5 on height ≤ 1 for 8/3, 9/4, 10/5, 11/6, 12/7, 13/8 | line 92 | 0 valid for each, by two solvers |
| 9/6 has 112 raw sets in 8 orbits of sizes 4, 12, 12, 12, 12, 12, 24, 24 | lines 75–77 | 112, the same orbit sizes, exact set equality with `logs/h1_9_6_nosym.log` |
| 10/6 has exactly one orbit on height ≤ 1 | line 73 | 4 raw sets forming one orbit; it contains the `FOUND` set of `logs/h1_10_6.log` |
| closure: 18 lines, 45 points, 0 hits for k = 1 (45 sets) and k = 2 (990 sets), for both configurations | lines 137–143 | the same numbers for both |

The script also prints the min|B| histograms. For example, among the 715 nine-point subsets exactly 112 have
min|B| = 6 and none has min|B| ≤ 5.

## What this does not cover

- **The height ≤ 2 pool (49 points) and the grid pools** (5×5 + D = 2, 6×6 + D = 1, 6×6 + D = 2), and with them
  the h2 and grid rows of the gap-5 table and the grid 10/6 counts (472, 396, 1,184). They still rest on `search.c`
  alone, apart from `verify.py`'s check of the found sets.
- 14/9 on height ≤ 1 is vacuous (13 points) and is not run.
- The closure test, like `closure.py`, adds only points from the 45 intersection points of C. For k = 1 the README's
  argument (lines 144–147) shows that this covers every added point. For k = 2 only pairs from the 45 are tried.
- The pool results are statements about subsets of this one 13-point pool. They say nothing about other points.

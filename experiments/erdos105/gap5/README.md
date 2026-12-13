# Erdős #105: search for gap 5 (|B| ≤ |A| − 5) — computation only

**Nothing in this folder is Lean-checked, and nothing here is a proof.** Every negative result below is an
exhaustive computer search **inside one stated finite pool of candidate points for A**. It says nothing about
configurations that use other points.

Context. In `erdos_105` (Formal Conjectures), A and B are finite disjoint sets in ℝ², A is not collinear, and every
line through two points of A contains a point of B. The swarm proved `variants.sub_four` (|A| = 10, |B| = 6, so
|B| = n − 4 is possible) in `ErdosSwarm/Erdos105SubFour.lean` (task t-b6f6c4d258). FC lists |B| ≥ n − O(1) as open.
This folder searches for **gap 5**: |A| = n with a B of size at most n − 5.

## Setting

Points are integer homogeneous coordinates (x, y, z) in the real projective plane, and z = 0 points are directions
(points at infinity). Any finite configuration in ℝP² can be moved into ℝ² by a projective map that sends a line
missing A ∪ B to infinity, and that map preserves collinearity. So a projective solution gives an affine one, and
vice versa. **B is not restricted to the pool.** The cover check considers every intersection point of two lines
of A that is not in A, at infinity too. A B point on only one line of A is always available, since a line has
infinitely many points. Searching for |B| ≤ NB covers every gap ≥ n − NB.

Pools for A:
- **height ≤ H**: all projective points with gcd 1 and max(|x|, |y|, |z|) ≤ H. That is 13 points for H = 1 and
  49 for H = 2.
- **grid N×N + D**: the affine N×N grid (z = 1) plus the primitive directions (dx, dy, 0) with |dx|, |dy| ≤ D.
  5×5 + D = 2 is 25 + 8 = 33 points; 6×6 + D = 1 is 36 + 4 = 40 points; 6×6 + D = 2 is 44 points.

## Files

| file | what it does |
|---|---|
| `search.c` | Exhaustive DFS over subsets A of a pool, with an exact cover check for B (C stdlib only). |
| `verify.py` | Independent check of `FOUND` sets. It builds an explicit B from the intersection points and checks the #105 conditions exactly. |
| `orbits.py` | Checks the symmetry reduction: raw solutions against the reduced run. |
| `profile.py` | Line profiles of the gap-4 (10/6) solutions. |
| `translates.py` | Counts raw grid 10/6 sets, the ones without a direction point, and the classes up to x-translation. |
| `closure.py` | Adds 1–2 intersection points of its lines to a 10/6 and tests for gap 5. |
| `reproduce.sh` | Rebuilds `search.c` in a temp dir, reruns the quick checks (a)–(c) and the closure test, and compares the output with `logs/` byte for byte. Takes about 2 min. |
| `logs/*.log` | Combined stdout+stderr of each run: `FOUND:` lines, then `prog`/`nodes … found …` progress and totals. |

Build (no binary is committed): `gcc -O2 -o search search.c`.
Usage: `./search 0 NA NB maxfound N D` (grid pool) or `./search 1 NA NB maxfound H` (height pool).
With `W=k WID=i`, a run explores only the depth-4 nodes whose running count is ≡ i (mod k). The search above depth 4
is the same in every run, so the k runs with WID = 0..k−1 together cover the whole search. `NOSYM=1` turns the symmetry reduction off. Every log was made with `./search ... > logs/NAME.log 2>&1`.
All runs are deterministic, so a rerun reproduces its log exactly.

## Prunes (each is a necessary condition for every subset S of a valid A)

1. **lines(S) ≤ NB·⌊|S|/2⌋.** The lines of S through one B point meet only at that B point, which is not in A.
   So they use disjoint pairs of S.
2. **Each point p ∈ S lies on at most NB lines of S.** Two lines of S through p meet only at p, which is in A. So a
   B point lies on at most one of them, and each of them needs its own B point.
3. **Exact cover check** at |S| ≥ 7 and at |S| = NA: can at most NB points outside A meet every line of S? Points
   on ≥ 2 lines are intersection points of lines of S. Two lines of S meet outside S exactly when they share no
   point of S. A point on one line counts as one line covered.
4. **Symmetry (height pools only):** keep S only if its sorted index list is lex-minimal under the 24 signed
   coordinate permutations. These are projective maps, they send the pool to itself and keep conditions 1–3. If
   some image of a prefix of S is lex-smaller than that prefix, the same image of S is lex-smaller than S. So the
   lex-minimal member of each orbit survives every prefix test. (b) below checks this on a known case.
5. **Translation (grid pools only):** a set with no direction point is kept only if it meets column x = 0. Any
   such set can be translated in x until it does, and it stays in the grid. This prune only reduces sets with no
   direction point. Every grid 10/6 listed below contains a direction point, so prune 5 never applies to them, and
   their counts include x-translates (see the Gap-4 section).

`search.c` refuses NB·⌊NA/2⌋ > 64, the limit of its 64-bit line masks. So 15/10 was not run. It is vacuous on
height ≤ 1 anyway, since that pool has only 13 points.

## Reproducible checks (criterion 4)

Run `sh reproduce.sh`, or the commands below by hand. Each command is compared with `diff` or `cmp` against its log.

**(a) Positive control (gap 4).** `./search 1 10 6 1 2` finds a 10/6 at node 26 in the height ≤ 2 pool
(`logs/control_h2_10_6.log`). Then `python3 verify.py 6 logs/control_h2_10_6.log` prints an explicit 6-point B and `OK`.
Also: `./search 1 10 6 100000 1` finds exactly **one** 10/6 orbit on height ≤ 1 (`logs/h1_10_6.log`, 210 nodes).

**(b) Orbit sanity.** On height ≤ 1 with 9/6, `NOSYM=1 ./search 1 9 6 100000 1` finds **112** sets
(`logs/h1_9_6_nosym.log`), and `./search 1 9 6 100000 1` keeps **8** (`logs/h1_9_6.log`).
`python3 orbits.py logs/h1_9_6_nosym.log logs/h1_9_6.log` reports 8 orbits with sizes 4, 12, 12, 12, 12, 12, 24, 24
(sum 112). The reduced run hits each orbit exactly once, and the raw set is closed under the group: `OK`.
`python3 verify.py 6 logs/h1_9_6_nosym.log` gives `checked 112 failed 0`.

**(c) Exhaustive negative runs.** For example, `./search 1 11 6 100000 1` ends with `nodes 100 found 0` in well
under a second (`logs/h1_11_6.log`). The longer `W=2 WID=0 ./search 1 11 6 100000 2` and
`W=2 WID=1 ./search 1 11 6 100000 2` end with `nodes 1908086 found 0` and `nodes 1910405 found 0`, about 1 min each
on a loaded 4-core host (`logs/h2_11_6_w0.log`, `logs/h2_11_6_w1.log`).

## Results

### Gap 5: no solution in these pools (exhaustive)

| pool | sizes NA/NB searched (NB = NA − 5) | command | logs |
|---|---|---|---|
| height ≤ 1 (13 pts) | 8/3, 9/4, 10/5, 11/6, 12/7, 13/8, 14/9 | `./search 1 NA NB 100000 1` | `h1_NA_NB.log` |
| height ≤ 2 (49 pts) | 8/3, 9/4, 10/5 | `./search 1 NA NB 100000 2` | `h2_NA_NB.log` |
| height ≤ 2 (49 pts) | **11/6, 12/7** | `W=2 WID=i ./search 1 NA NB 100000 2`, i = 0, 1 | `h2_11_6_w{0,1}.log`, `h2_12_7_w{0,1}.log` |
| 5×5 grid + D = 2 (33 pts) | 8/3, 9/4, 10/5, 11/6 | `./search 0 NA NB 100000 5 2` | `grid5_d2_NA_NB.log` |
| 5×5 grid + D = 2 (33 pts) | **12/7** | `W=2 WID=i ./search 0 12 7 100000 5 2`, i = 0, 1 | `grid5_d2_12_7_w{0,1}.log` |
| 6×6 grid + D = 1 (40 pts) | 8/3, 9/4, 10/5, 11/6 | `./search 0 NA NB 100000 6 1` | `grid6_d1_NA_NB.log` |
| 6×6 grid + D = 1 (40 pts) | **12/7** | `W=2 WID=i ./search 0 12 7 100000 6 1`, i = 0, 1 | `grid6_d1_12_7_w{0,1}.log` |

Each log ends with `nodes … found 0`. On height ≤ 1, 13/8 is the whole pool (one node), and 14/9 has no
candidate set at all (the pool has 13 points). So |A| = 11..15 is settled there: 11–13 by search, 14 and 15
vacuously. The NA < 8 cases need no search, since a non-collinear A spans at least NA lines (de Bruijn–Erdős) and
prune 1 then requires NA ≤ (NA − 5)·⌊NA/2⌋, which fails for NA ≤ 7.

So a gap-5 example with |A| ≤ 12 cannot lie inside the height ≤ 2 pool or inside either grid pool.
Run times on a loaded 4-core host, four or more runs at once: h2 11/6 about 1 min per worker, h2 12/7 about 6 min per
worker, grid 11/6 1.5 min (5×5) and 4 min (6×6), grid 12/7 4.5 min (5×5) and 11 min (6×6) per worker.

### Unfinished (no claim)

- **13/8 on height ≤ 2: UNFINISHED.** An earlier run of the same algorithm (`W=3`, before the code moved into
  this folder) was stopped after 15 min still inside its first depth-2 prefix (0, 1). No log is committed, and
  nothing is claimed.
- Not run: 12/7 on the 6×6 + D = 2 pool, and anything on height ≤ 3 (145 points), which is too big for these prunes.

### Gap-4 (10/6) structure

Enumerations of every 10/6 in three grid pools. The counts are **raw sets in the pool, x-translates included**:
every one of these sets contains a direction point, so prune 5 never applied. `python3 translates.py logs/grid*_10_6.log`
(`logs/translates_10_6.log`) confirms 0 sets without a direction point. It also counts the classes up to x-translation,
shifting the affine points so that their minimum x is 0: 264, 142 and 436.

| pool | command | raw sets | up to x-translation | log |
|---|---|---|---|---|
| 5×5 + D = 2 | `./search 0 10 6 1000000 5 2` | 472 | 264 | `grid5_d2_10_6.log` |
| 6×6 + D = 1 | `./search 0 10 6 1000000 6 1` | 396 | 142 | `grid6_d1_10_6.log` |
| 6×6 + D = 2 | `./search 0 10 6 1000000 6 2` | 1184 | 436 | `grid6_d2_10_6.log` |

`python3 verify.py 6 logs/grid*_10_6.log` checks all 2,052 with an explicit B.
`python3 profile.py logs/grid*_10_6.log logs/h1_10_6.log logs/control_h2_10_6.log` reports that **every one** of these 2,054 sets has 18 lines, of which nine have ≥ 3 points, with sizes (4, 4, 4, 3, 3, 3, 3, 3, 3). The three 4-point lines pass
through one common point of A. Counting lines with ≥ 3 points, the points of A lie on (4, 4, 4, 3, 3, 3, 3, 2, 2, 2) of them.
(Correction to my swarm post 36712: this is **not** "a Pappus 9₃ plus one point". Without the common point, the
other nine points are not a 9₃ configuration, because their incidences are 4, 4, 4, 3, 3, 3, 2, 2, 2.)
The same holds for every x-translate, since translation preserves lines. This is an observation about the
solutions in these pools, not a theorem.

### Closure test

`python3 closure.py "$(grep -m1 FOUND logs/h1_10_6.log)"` and
`python3 closure.py "$(grep -m1 FOUND logs/control_h2_10_6.log)"` take a 10/6 configuration C (the height ≤ 1 one
and the height ≤ 2 control). Each C has 18 lines and 45 intersection points outside C. For k = 1 and k = 2, the
script tests every A = C + k of those points for gap 5, that is NB = 6 for |A| = 11 and NB = 7 for |A| = 12. Both
give **0 hits**: 45 sets for k = 1 and 990 for k = 2 (`logs/closure_h1.log`, `logs/closure_h2.log`).
For k = 1 this covers every possible added point Q of the plane for these two realizations. The lines from Q to
the 10 points of C sort those points into classes. Prune 2 allows at most 6 classes, so the classes hold at least
4 points more than their number. A class of ≥ 2 points is a line of C through Q, which has at most 4 points and so
adds at most 3. Hence Q lies on ≥ 2 lines of C, and it is one of the 45. For k = 2, only pairs from the 45 were tried.

# Independent recount of the §6 table (Erdős #944, squareGraph s 2 2)

`indep_check.py` re-derives the class table of NOTES.md §6 for s = 2..8, and checks the Theorem directly for
s = 2, 3. It was written from the definitions in NOTES §0 (N, D, the graph) and §5 (the maps x ↦ ux + t, u ∈ {±1, ±2s})
alone. It does not import, exec or open `check.py` or `reduction_check.py`. It uses only the Python standard library,
with exact integer arithmetic. The §6 numbers appear in the script only in `EXPECTED`, for the final comparison.
**This is computation, not a proof, and nothing here is Lean-checked.**

## Command

From the repository root:

```
python3 -I experiments/erdos944/square-2x2-proof/indep_check.py           # default run, about 17-26 s
python3 -I experiments/erdos944/square-2x2-proof/indep_check.py --plain   # adds a second bound for s <= 6, about 19 s
```

Runtime: 17.3 s wall time on one core, 108 MB peak RSS (Python 3.12.3, 4-core host at load about 3, 2026-12-14).
A run at load about 2 took 25.7 s. s = 8 accounts for 14–22 s of that. The script refuses to run under
`python3 -O`, because its checks are `assert`s. It rejects every argument except `--plain`.

## Method

- **Graph.** N = 4s²+1 and D = {i + 2sj : |i|, |j| ≤ s−1} mod N. Two vertices x ≠ y are adjacent iff y − x ∉ D.
  The script asserts that |D| = (2s−1)², that D = −D, that G is (N − |D|)-regular, and that u·D = D for
  u ∈ {1, −1, 2s, −2s}. The last makes x ↦ ux + t an automorphism, as §5 says.
- **(a) Classification.** An independent set containing 0 lies in D. So the maximal independent sets containing 0
  are {0} ∪ C, where C is a maximal clique of the "near" graph (difference in D) on D∖{0}.
  - Bron–Kerbosch with pivoting lists those of size ≥ s²−s+2. A branch is cut when |R| + cover(P) < s²−s+2, where
    cover(P) is the number of cliques in a greedy clique cover of P in G. An independent set meets each clique of G
    at most once.
  - Each set found is re-checked to be independent and maximal.
  - The classes are the orbits under x ↦ ux + t. Each class has members containing 0, so the script groups the sets
    found into orbits. It asserts that every orbit member containing 0 was found.
  - The canonical form of a class is its smallest sorted tuple with 0 as an element.
  - `--plain` repeats s ≤ 6 with the plain bound |R| + |P|. It asserts the same sets.
- **Tile.** For each s, the unique class of size s² must have the canonical form of the tile {i + 2sj : 0 ≤ i, j < s}.
  The tile itself is checked to be a maximal independent set.
- **Outside degrees.** For each δ = s² − |M|, the script reports min over classes of min_{x∉M} d_M(x).
  NOTES §6 (lines 152–154) says this is s for the tile and 1 for every δ ≥ 1, and the script asserts that.
- **(b) Direct minimum of e(T)**, over all T with |T| = s²+1, for s = 2, 3. This uses no Lemma L5.
  - G is a circulant, so 0 = min T may be fixed.
  - For budgets b = 0, 1, 2, … a depth-first search over increasing vertices decides whether some T has e(T) ≤ b.
    A partial T with k vertices left is cut when e(T) + (the k smallest d_T(y) over the remaining candidates) > b.
    The first budget that succeeds is the minimum, and every smaller budget is refuted exhaustively.
  - The witness's e(T) is recomputed from D.
  - Second method: if e(T) ≤ s−1, deleting one endpoint of each edge leaves an independent subset of size ≥ s²−s+2.
    So the script runs over every independent I ∋ 0 with |I| = s²−s+2 and every (s−1)-set X outside I, and
    computes e(I ∪ X) = Σ d_I(x) + e(X). For s = 3 that is 88 sets I.
  - For s = 2 a plain loop over all C(17, 5) = 6188 five-sets, with 0 not fixed, gives the minimum a third time.

## Output (default run)

```
(a) maximal independent sets of size >= s^2-s+2, classes under x -> u x + t, u in {+-1, +-2s}
s=2 N=17: 4 sets contain 0; 1 classes {4: 1}  (0.0 s)
      unique size-s^2 class = tile: ok; min outside degree by delta {0: 2}
s=3 N=37: 25 sets contain 0; 2 classes {9: 1, 8: 1}  (0.0 s)
      unique size-s^2 class = tile: ok; min outside degree by delta {0: 3, 1: 1}
s=4 N=65: 104 sets contain 0; 3 classes {16: 1, 15: 1, 14: 1}  (0.0 s)
      unique size-s^2 class = tile: ok; min outside degree by delta {0: 4, 1: 1, 2: 1}
s=5 N=101: 351 sets contain 0; 6 classes {25: 1, 24: 2, 23: 2, 22: 1}  (0.0 s)
      unique size-s^2 class = tile: ok; min outside degree by delta {0: 5, 1: 1, 2: 1, 3: 1}
s=6 N=145: 1596 sets contain 0; 15 classes {36: 1, 35: 2, 34: 4, 33: 2, 32: 6}  (0.3 s)
      unique size-s^2 class = tile: ok; min outside degree by delta {0: 6, 1: 1, 2: 1, 3: 1, 4: 1}
s=7 N=197: 5324 sets contain 0; 35 classes {49: 1, 48: 3, 47: 6, 46: 6, 45: 9, 44: 10}  (2.5 s)
      unique size-s^2 class = tile: ok; min outside degree by delta {0: 7, 1: 1, 2: 1, 3: 1, 4: 1, 5: 1}
s=8 N=257: 16712 sets contain 0; 75 classes {64: 1, 63: 3, 62: 9, 61: 10, 60: 16, 59: 14, 58: 22}  (14.4 s)
      unique size-s^2 class = tile: ok; min outside degree by delta {0: 8, 1: 1, 2: 1, 3: 1, 4: 1, 5: 1, 6: 1}
(a) all rows s = 2..8 equal NOTES §6 lines 143-149
(b) direct minimum of e(T) over all T with |T| = s^2+1 (no Lemma L5)
s=2: no T with e(T) <= 1 (exhaustive, 0 = min T); min e(T) = 2, attained by [0, 1, 2, 4, 5]  (0.0 s)
      second method: 4 independent 4-sets I containing 0, each with every (s-1)-set X outside: min = 2, e.g. [0, 1, 2, 4, 5]  (0.0 s)
      plain loop over all C(17,5) sets: min e(T) = 2
s=3: no T with e(T) <= 2 (exhaustive, 0 = min T); min e(T) = 3, attained by [0, 1, 2, 3, 6, 7, 8, 12, 13, 14]  (0.0 s)
      second method: 88 independent 8-sets I containing 0, each with every (s-1)-set X outside: min = 3, e.g. [0, 1, 2, 3, 6, 7, 8, 12, 13, 14]  (0.0 s)
(b) the Theorem's bound s is attained and is the minimum for s = 2, 3
total 17.3 s
```

With `--plain`, the rows for s = 2..6 are each followed by `--plain: bound |R|+|P| gives the same N sets`, with
N = 4, 25, 104, 351, 1596 (s = 6 takes 1.6 s). The total was 19.3 s.

Both witnesses are a tile plus one point: {0, 1, 4, 5} ∪ {2} for s = 2, and {i + 6j : 0 ≤ i, j ≤ 2} ∪ {3} for s = 3.

## What this confirms

| NOTES claim | where | independent result |
|---|---|---|
| class counts and size distributions for s = 2..8 | §6, lines 143–149 | the same 1, 2, 3, 6, 15, 35, 75 classes with the same size dicts |
| the only class of size s² is the tile | §6, line 152 | asserted for s = 2..8 |
| min outside degree is s for the tile and 1 for every δ ≥ 1 | §6, lines 153–154 | the same for s = 2..8 |
| the Theorem (every (s²+1)-set spans ≥ s edges) for s = 2, 3 | §0, line 26 | direct minimum 2 and 3, by two methods (three for s = 2), without L5 |

**Why (b) gives 2 for s = 2 while the table says "none (no T exists)".** The table's last column is a minimum over
the search space of Lemma L5 only. For s = 2, L5's condition 1 forces δ = 0, so M is the tile. By L4, no outside
vertex then has d_M(x) ≤ s − 1 − δ = 1, so that search space is empty. The minimum over *all* 5-sets is 2 = s,
attained by the tile plus one point, as the Theorem requires. For s = 3 the two minima agree (3).

## What this does not cover

- **The s = 9 row** (193 classes) is not run.
- **The "min e(T) in the search" column for s ≥ 4.** It rests on Lemma L5 (paper) and the search in
  `reduction_check.py`. Here only s = 2, 3 are checked directly, so the Theorem for 4 ≤ s ≤ 9 is still as strong
  as L5 plus `reduction_check.py`.
- **L1–L4 and the §8 remarks**, which `check.py` checks. They are not re-run here.
- **The paper lemmas** (L1–L5 and the gluing to `Hyp944` in §0) are not re-proved.

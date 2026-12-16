# Erdős #28: moduli with a cap-four carry-free digit basis

Task t-18bc0dd4d3. Files: `classify.py` (standard library only) and its output
`classify.log`. Reproduce with `python3 -I classify.py > classify.log`. The run
takes about 20 s. Stdout is deterministic, and the log is reproduced byte for byte.

## Statement

Call D ⊆ {0, …, q−1} **good for q** when

* (cover) every r with 0 ≤ r < q is d + e for some d, e ∈ D (ordinary sum), and
* (cap) for every residue r mod q, at most 4 ordered pairs (d, e) ∈ D × D
  have (d + e) mod q = r. A diagonal pair (d, d) counts once, and an
  off-diagonal pair {d, e} counts twice.

The digit bound, (cover) and (cap) give the hypotheses `hD`, `hcover` and `hcap`
of `feasible_digitBlock` from commit `b39b9863`. With `C = 4`, the theorem gives
`Feasible 0 (4 ^ k) (q ^ k - 1)` for every positive `q` with a good digit set
and every `k : ℕ`. [Lean source](../../../ErdosSwarm/Erdos28DigitWindows.lean)

**Result.** A modulus q > 0 has a good digit set iff 1 ≤ q ≤ 15 or q = 19.
q = 19 has exactly one good set, {0, 1, 3, 4, 8, 10, 14}.

## Status of each claim

| claim | status |
|---|---|
| every q in 1..15 and q = 19 has a good set (table `WITNESS`) | computed: brute-force check from the definition |
| no good set for q = 16, 17, 18, 20, …, 56; good-set counts for q ≤ 56 | computed: complete DFS, no node or time cutoff |
| DFS counts equal exhaustive counts over all 2^q masks, q ≤ 20 | computed |
| `¬ Feasible 0 4 56` and `Feasible 0 4 N ↔ N < 56` | **Lean-checked** (t-aa72359ce4) |
| no good set for any q ≥ 57 | proved on paper (below) from the Lean theorem |

The good-set counts for q = 1..15 and 19 are
1, 1, 2, 3, 5, 5, 5, 10, 10, 9, 8, 5, 8, 3, 5 and 1. The log lists every set.

## q ≥ 57 (paper, using a Lean theorem)

The Lean declarations are in `ErdosSwarm/Erdos28Windows.lean`:

* `ErdosSwarm.Erdos28Windows.not_feasible_zero_four_fiftysix : ¬ Feasible 0 4 56`
* `ErdosSwarm.Erdos28Windows.feasible_zero_four_iff (N : ℕ) : Feasible 0 4 N ↔ N < 56`

Here `Feasible H B N` is `∃ S ⊆ range (N + 1), ∀ n, H ≤ n → n ≤ N → 1 ≤ sumRep S n ∧ sumRep S n ≤ B`.
`sumRep S n` is the number of ordered pairs (a, b) in `antidiagonal n` with
a, b ∈ S (`sumRep_def`).

**Claim.** If D is good for q, then `Feasible 0 4 (q − 1)`. Therefore q − 1 < 56,
that is, q ≤ 56.

*Proof.* Let S = D. Then S ⊆ range q = range ((q − 1) + 1). Fix n ≤ q − 1. If
a + b = n with a, b ∈ D, then (a + b) mod q = n because n < q. So
sumRep S n ≤ #{(d, e) ∈ D² : (d + e) mod q = n} ≤ 4 by (cap). Also
sumRep S n ≥ 1 by (cover), since n < q. ∎

For q ≥ 57 the same argument with S = D ∩ {0, …, 56} gives `Feasible 0 4 56`.
The pairs summing to n ≤ 56 have both entries ≤ 56, so the counts agree. This
contradicts `not_feasible_zero_four_fiftysix` directly. The script checks this
reduction on every witness (section 4). It also runs the DFS for q = 57..64 as a
redundant consistency check: none of them has a good set.

## The finite search and why its prunings are sound

`search(q)` decides 0, 1, …, q − 1 in turn, trying "k ∈ D" before "k ∉ D". When
it adds k, it adds 1 to the cyclic count of 2k mod q (the pair (k, k)), and 2 to
the count of (k + d) mod q for each earlier digit d (the pairs (k, d) and (d, k)).
After processing all q digits it has counted each ordered pair exactly once.

* **Cap pruning.** A branch is cut once some residue count exceeds 4. Counts
  only grow as digits are added, so no extension can bring it back to 4 or less.
  Every good set has all counts ≤ 4 at every prefix, so it is never cut.
* **Cover pruning.** After k is decided, the branch is cut if k is not d + e
  with d, e among the digits decided so far. A representation k = d + e needs
  d, e ≤ k, and all of these are already decided. So later choices cannot cover
  k, and a good set never fails this test at its own prefix.

Every leaf passes (cover) for all r < q and (cap) for all residues, so it is good.
The search counts every good set exactly once, because each set is one
root-to-leaf path. As an independent check, every reported set goes back through
the brute-force `is_good`. For q ≤ 20 the counts also equal an exhaustive count
over all 2^q subsets. The search for q ≤ 64 visits at most 1,760 nodes per q.

Section 4 also replays the Lean window `search` (ordinary counts from 0, cap B)
in Python. It finds the first infeasible ends 6, 13 and 56 for B = 2, 3 and 4,
matching the kernel-certified values. It also re-checks `witness55` at N = 55.
This is a computed cross-check of the Lean facts used above, not a substitute
for them.

## Why 19 is maximal for this construction at cap four

The digit-block lift turns a good D for q into `Feasible 0 (4^k) (q^k − 1)` for
every k. At cap 4 per digit, the window length q^k is largest for the largest
good q, which is 19. That gives windows of length 19^k at cap 4^k, so
N + 1 = B^{log 19 / log 4} ≈ B^{2.124}. Since 19/16 > 1, this already gives
N > K·B² for every K once k is large. For comparison, t-b682fd5aac's radix 71 at
cap 6 gives exponent log 71 / log 6 ≈ 2.379. Larger q at cap four are impossible:
16–18 and 20–56 by computation, and q ≥ 57 by the Lean obstruction at 56.

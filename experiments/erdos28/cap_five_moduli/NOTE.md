# Erdős #28: moduli with a cap-five carry-free digit basis

Task t-ffb415d760. Files:

* `classify.py` (standard library only) and its output `classify.log`. Reproduce
  with `python3 -I classify.py > classify.log`. The run takes about 21 s and needs
  no network. Stdout is deterministic, and the log is reproduced byte for byte.
  The elapsed time goes to stderr.
* `CheckRadixTwentyEight.lean`, a fixture that imports only `ErdosSwarm`, for the
  Lean module `ErdosSwarm/Erdos28RadixTwentyEight.lean`. Check it with
  `lake env lean -DwarningAsError=true experiments/erdos28/cap_five_moduli/CheckRadixTwentyEight.lean`.
  It takes about 4 minutes, about 130 s of which is kernel checking.

## Statement

Call D ⊆ {0, …, q−1} **good for q** when `GoodDigits q 5 D` holds
(`ErdosSwarm/Erdos28DigitBases.lean`, t-e36969091b):

* (cover) every r with 0 ≤ r < q is d + e for some d, e ∈ D (an ordinary sum), and
* (cap) for every residue r mod q, at most 5 ordered pairs (d, e) ∈ D × D have
  (d + e) mod q = r. A diagonal pair (d, d) counts once, and an off-diagonal pair
  {d, e} counts twice.

These are the hypotheses of `feasible_digitBlock` (t-239b30e858) with C = 5.

**Result.** A modulus q > 0 has a good digit set iff 1 ≤ q ≤ 23 or
q ∈ {25, 27, 28}. At q = 28 the only good set is
`digits28 = {0, 1, 2, 4, 5, 8, 10, 17, 22}`.

## Status of each claim

| claim | status |
|---|---|
| `GoodDigits 28 5 digits28` | **Lean-checked** (`goodDigits_twentyeight_five`) |
| `Feasible 0 (5^k) (28^k − 1)` for every k | **Lean-checked** (`feasible_twentyeight`, through `feasible_digitBlock`) |
| a good D for q gives `Feasible 0 C (q − 1)`; so `¬ Feasible 0 C N` gives q ≤ N | **Lean-checked** for every q, C, N (`feasible_pred_of_goodDigits`, `le_of_goodDigits_of_not_feasible`) |
| the `digitBases` counts for q = 1..15 at cap 5 are 1, 1, 2, 3, 6, 9, 14, 16, 35, 36, 50, 38, 80, 50, 99 | **Lean-checked** in the fixture (`decide +kernel`), equal to the computed counts |
| every q in 1..23, 25, 27, 28 has a good set (table `WITNESS`) | computed: brute-force check from the definition |
| no good set for q = 24, 26, 29, …, 70; good-set counts for every q ≤ 70; uniqueness at 28 | computed: complete DFS, no node or time cutoff |
| DFS counts equal exhaustive counts over all 2^q masks, q ≤ 20 | computed |
| `¬ Feasible 0 5 70` (no cap-five window on [0, 70]) and `Feasible 0 5 69` | **Lean-checked (t-a1db0be791)**: `not_feasible_zero_five_seventy`, `feasible_zero_five_sixtynine` and `feasible_zero_five_iff` (`Feasible 0 5 N ↔ N < 70`) in `ErdosSwarm/Erdos28CapFive.lean`; fixture `experiments/erdos28/cap_five_window/CheckCapFive.lean`. The two searches of section 5 remain as computed cross-checks. |
| no good set for any q ≥ 71 | both ingredients are **Lean-checked**: `le_of_goodDigits_of_not_feasible` (`Erdos28RadixTwentyEight.lean`) applied to `not_feasible_zero_five_seventy` (`Erdos28CapFive.lean`) gives q ≤ 70 for every q with a good set. No single named theorem combines them; the combination is a one-line term. |

The good-set counts are 1, 1, 2, 3, 6, 9, 14, 16, 35, 36, 50, 38, 80, 50, 99, 66,
81, 20, 67, 13, 42, 7, 21 for q = 1..23, then 16, 10 and 1 for q = 25, 27 and 28.
That makes 784 sets in total. The log lists every one.

## q ≥ 71: restriction to the window [0, 70]

`Feasible H B N` is `∃ S ⊆ range (N + 1), ∀ n, H ≤ n → n ≤ N → 1 ≤ sumRep S n ∧ sumRep S n ≤ B`,
where `sumRep S n` counts the ordered pairs (a, b) with a + b = n and a, b ∈ S.

**Claim.** If D is good for q, then `Feasible 0 5 (q − 1)`. Consequently, if
`¬ Feasible 0 5 N`, then q ≤ N.

*Proof.* Take S = D ⊆ range q. Fix n ≤ q − 1. Each pair with a + b = n and
a, b ∈ D has (a + b) mod q = n, because n < q. So sumRep D n ≤ 5 by (cap).
Also sumRep D n ≥ 1 by (cover). If q > N, the window `Feasible 0 5 (q − 1)` restricts
to `Feasible 0 5 N`: take S ∩ {0, …, N}. A pair summing to n ≤ N has both
entries ≤ N, so the counts agree. ∎

In Lean, this is `feasible_pred_of_goodDigits` (the k = 1 case of
`feasible_digitBlock`) followed by `Feasible.of_le`. The result is
`le_of_goodDigits_of_not_feasible`, proved for every q, C and N. The fixture
specializes it to C = 5 and N = 70 under the hypothesis `¬ Feasible 0 5 70`.
That hypothesis is now Lean-checked as `not_feasible_zero_five_seventy` in
`ErdosSwarm/Erdos28CapFive.lean` (t-a1db0be791), so
`le_of_goodDigits_of_not_feasible hq h not_feasible_zero_five_seventy` proves
q ≤ 70 for every good D at cap 5. No single named theorem in the repository
states this combination.

Section 5 of the log, written before that Lean proof, computes the same
hypothesis. Its two independent searches remain as cross-checks:

* `ordinary_first_failure` replays the Lean window `search` (ordinary counts
  from 0, cap B; it decides k ∈ S in turn and drops a branch once the count at k
  leaves [1, B]). The count at k depends only on S ∩ [0, k], so the pruning is
  sound. For B = 2, 3, 4 it finds the first infeasible ends 6, 13 and 56, which
  match the kernel-certified values in `Erdos28Windows`. For B = 5 it finds 70,
  after 102,272 nodes.
* `count_windows` is a separate bitmask implementation that counts all windows.
  It finds 29 windows on [0, 69] and 0 on [0, 70].
* `WITNESS69 = {0, 1, 2, 3, 4, 6, 11, 12, 18, 22, 26, 31, 39, 44, 52, 58, 65}` is
  checked from the definition to be a window on [0, 69].
* As a forward check of the claim, all 784 good sets D give `Feasible 0 5 (q − 1)`.

The DFS also runs for q = 71..81 as a redundant consistency check, and none of
those q has a good set.

## The finite search and why its two prunings are sound

`search(q)` decides 0, 1, …, q − 1 in turn, trying "k ∈ D" before "k ∉ D". When
it adds k, it adds 1 to the cyclic count of 2k mod q (the pair (k, k)), and 2 to
the count of (k + d) mod q for each earlier digit d (the pairs (k, d) and (d, k)).
At a leaf, every ordered pair has been counted exactly once.

* **Cap pruning.** A branch is cut once some residue count exceeds 5. Counts
  only grow as digits are added, so no extension can bring the count back to 5
  or less. Every prefix of a good set keeps all counts ≤ 5, so a good set is
  never cut.
* **Cover pruning.** After k is decided, the branch is cut if k is not d + e
  with d, e among the digits decided so far. A representation k = d + e needs
  d, e ≤ k, and all of these are already decided. So later choices cannot cover
  k, and a good set never fails this test at its own prefix.

Every leaf passes (cover) for all r < q and (cap) for all residues, so every
leaf is good. Each set is one root-to-leaf path, so the search counts every good
set exactly once. Two independent checks back this up. Every reported set goes
back through the brute-force `is_good`. For q ≤ 20 the counts also equal an
exhaustive count over all 2^q subsets, which is more than the q ≤ 15 the task
asks for. The search visits at most about 33,400 nodes per q for q ≤ 81.

## Comparison with cap four

The digit-block lift turns a good D for q at cap 5 into windows of length q^k at
cap 5^k. The best radix is 28, which gives N + 1 = B^{log 28 / log 5} ≈ B^{2.070}.
At cap four the best radix is 19 (t-18bc0dd4d3), which gives exponent
log 19 / log 4 ≈ 2.124. So cap five is worse for this one-digit construction.
In both cases 28/25 > 1 and 19/16 > 1, so the windows beat K·B² for every K once
k is large. t-b682fd5aac's radix 71 at cap 6 gives exponent ≈ 2.379.

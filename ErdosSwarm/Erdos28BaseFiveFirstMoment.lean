import ErdosSwarm.Erdos28DigitPrefixTotals
import ErdosSwarm.Erdos28DigitPolynomialGrowth

/-!
# The exact first moment of the base-five count (Erdős Problem 28)

Write `R(n) = sumRep (digitFamily 5 {0, 1, 3}) n` for the number of ordered pairs of
numbers with base-five digits in `{0, 1, 3}` that sum to `n`. This file computes the exact
sum of `R` over a full base-five block `[0, 5^k)`.

The general top-digit recurrence `digitPrefixTotal_succ`
(`ErdosSwarm/Erdos28DigitPrefixTotals.lean`) reads `T(k+1) = u * (h^2)^k + v * T(k)`.
For the alphabet `{0, 1, 3}` in base five, `h = 3`, `u = 6` (the digit pairs with sum below
`4`: `0+0`, `0+1`, `1+0`, `1+1`, `0+3`, `3+0`) and `v = 2` (the pairs `1+3` and `3+1`).
So `T(k+1) = 6 * 9^k + 2 * T(k)` and `7 * T(k) = 6 * 9^k + 2^k`.

Below `5^k`, the count over the whole digit family agrees with the count over the `k`-digit
block (`sumRep_digitFamily_eq_block_of_lt`), so

  `7 * ∑_{n < 5^k} R(n) = 6 * 9^k + 2^k`,

and the mean of `R` on `[0, 5^k)` is `(6/7) (9/5)^k + (1/7) (2/5)^k`.
-/

namespace ErdosSwarm.Erdos28Windows

open AdditiveCombinatorics Finset

/-- `{0, 1, 3}` is a base-five alphabet. -/
private theorem baseFive_digits_subset : ({0, 1, 3} : Finset ℕ) ⊆ range 5 := by decide

/-- `u = 6`: the ordered pairs from `{0, 1, 3}` whose sum is below `4`. -/
private theorem baseFive_lowPairs : digitLowPairs 5 {0, 1, 3} = 6 := by decide

/-- `v = 2`: the ordered pairs from `{0, 1, 3}` whose sum is `4`, namely `1+3` and `3+1`. -/
private theorem baseFive_edgePairs : digitEdgePairs 5 {0, 1, 3} = 2 := by decide

/-- The base-five recurrence `T(k+1) = 6 * 9^k + 2 * T(k)`. -/
theorem baseFive_prefixTotal_succ (k : ℕ) :
    digitPrefixTotal 5 {0, 1, 3} (k + 1) = 6 * 9 ^ k + 2 * digitPrefixTotal 5 {0, 1, 3} k := by
  rw [digitPrefixTotal_succ baseFive_digits_subset, baseFive_lowPairs, baseFive_edgePairs]
  norm_num

/-- The base-five closed form `7 * T(k) = 6 * 9^k + 2^k`. -/
theorem baseFive_prefixTotal (k : ℕ) :
    7 * digitPrefixTotal 5 {0, 1, 3} k = 6 * 9 ^ k + 2 ^ k := by
  induction k with
  | zero => simp [digitPrefixTotal_zero]
  | succ k ih =>
    rw [baseFive_prefixTotal_succ, pow_succ, pow_succ]
    omega

/-- The exact first moment of the base-five count over a full block:
`7 * ∑_{n < 5^k} R(n) = 6 * 9^k + 2^k`. -/
theorem sum_range_sumRep_baseFive (k : ℕ) :
    7 * ∑ n ∈ range (5 ^ k), sumRep (digitFamily 5 {0, 1, 3}) n = 6 * 9 ^ k + 2 ^ k := by
  rw [← baseFive_prefixTotal k, digitPrefixTotal]
  congr 1
  refine sum_congr rfl fun n hn => ?_
  exact sumRep_digitFamily_eq_block_of_lt (by norm_num) (by decide) (mem_range.mp hn)

end ErdosSwarm.Erdos28Windows

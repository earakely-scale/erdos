import ErdosSwarm.Erdos28BaseFiveBounds

/-! Summing `baseFiveRun` over a block of `5 ^ k` words gives `3 (5^k − 3^k) / 2`.
Prepending any of the digits `0, 1, 2` extends the run by one. Prepending `3` or `4` clears it. -/

namespace ErdosSwarm.Erdos28Windows

open Finset

/-- Total length of the leading runs of digits below `3` over all `k`-digit base-five
words, including words with leading zeros. -/
theorem two_mul_sum_baseFiveRun_add (k : ℕ) :
    2 * ∑ n ∈ range (5 ^ k), baseFiveRun k n + 3 * 3 ^ k = 3 * 5 ^ k := by
  induction k with
  | zero => simp [baseFiveRun]
  | succ k ih =>
    have digit_sum (n : ℕ) (hn : n ∈ range (5 ^ k)) :
        ∑ t ∈ range 5, baseFiveRun (k + 1) (n + 5 ^ k * t) = 3 * (baseFiveRun k n + 1) := by
      simp only [sum_range_succ, sum_range_zero, baseFiveRun_succ (mem_range.mp hn)]
      norm_num
      omega
    rw [pow_succ' (5 : ℕ) k, sum_range_mul_radix, sum_comm, sum_congr rfl digit_sum,
      ← mul_sum, pow_succ (3 : ℕ)]
    simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_id, mul_one]
    omega

end ErdosSwarm.Erdos28Windows

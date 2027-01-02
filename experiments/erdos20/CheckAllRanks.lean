import ErdosSwarm

/-! Check the all-ranks bound, its sharp first case and all three remainders. -/
open ErdosSwarm.Erdos20
open _root_.Erdos20 (f)

example {n : ℕ} (hn : 1 ≤ n) : 2 * 10 ^ n ≤ 5 * n * (f n 3 - 1) ^ 2 :=
  twice_ten_pow_le_five_mul_rank_mul_sq hn

example : 2 * 10 ^ 1 = 5 * 1 * (f 1 3 - 1) ^ 2 := by
  rw [f_one (by decide : 2 ≤ 3)]
  decide

example : 2 * 10 ^ 6 ≤ 5 * 6 * (f 6 3 - 1) ^ 2 :=
  twice_ten_pow_le_five_mul_rank_mul_sq (by decide)

example : 2 * 10 ^ 7 ≤ 5 * 7 * (f 7 3 - 1) ^ 2 :=
  twice_ten_pow_le_five_mul_rank_mul_sq (by decide)

example : 2 * 10 ^ 8 ≤ 5 * 8 * (f 8 3 - 1) ^ 2 :=
  twice_ten_pow_le_five_mul_rank_mul_sq (by decide)

#print axioms ErdosSwarm.Erdos20.twice_ten_pow_le_five_mul_rank_mul_sq

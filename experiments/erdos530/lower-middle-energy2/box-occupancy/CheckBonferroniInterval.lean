import ErdosSwarm

/-! # Exact margins for the sixth-order interval certificate in §3 of POISSON.md -/

namespace CheckBonferroniInterval

open ErdosSwarm.Erdos530Bonferroni

private noncomputable def F₆ (x : ℝ) : ℝ :=
  x * bonferroniSum 6 (fun j => (1 / x ^ 2) ^ j / j.factorial)

example {x : ℝ} (hl : 17 / 20 ≤ x) (hr : x ≤ 15 / 16) : 127 / 200 < F₆ x :=
  lt_mul_bonferroniSum_six hl hr

example : F₆ (17 / 20) - 127 / 200 = 39119601339481 / 61689413353739400 := by
  norm_num [F₆, bonferroniSum, Finset.sum_range_succ, Nat.factorial_succ]

example : F₆ (15 / 16) - 127 / 200 = 4986599921467 / 3113912109375000 := by
  norm_num [F₆, bonferroniSum, Finset.sum_range_succ, Nat.factorial_succ]

example : (457 / 500 : ℝ) * (15 / 16) - 17 / 20 = 11 / 1600 := by norm_num

example : (253 / 400 : ℝ) ^ 2 - (63 / 100) ^ 2 * (257 / 256) = 4111 / 2560000 := by norm_num

end CheckBonferroniInterval

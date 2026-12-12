import ErdosSwarm

/-! Check the two ratio bounds on a geometric progression and the divisor example at two. -/

open Finset ErdosSwarm.Erdos1099

example : 3 + Real.log 8 ≤ 6 := by
  have h := le_sum_ratio (fun i => (2 : ℝ) ^ i) 3 (fun i _ => by positivity)
  norm_num [sum_range_succ] at h
  exact h

example : 6 ≤ 3 + Real.log 8 + 3 := by
  have h := sum_ratio_le (fun i => (2 : ℝ) ^ i) 3 (fun i _ => by positivity)
    (fun i _ => by rw [pow_succ]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) i])
  norm_num [sum_range_succ] at h
  exact h

example :
    ∑ i : Fin ((2 : ℕ).divisors.card - 1),
      ((Nat.nth (· ∣ 2) (i + 1) : ℝ) / Nat.nth (· ∣ 2) i) <
        (2 : ℕ).divisors.card + Real.log 2 := ratio_sum_two_lt

/-- info: 'ErdosSwarm.Erdos1099.le_sum_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Erdos1099.le_sum_ratio

/-- info: 'ErdosSwarm.Erdos1099.sum_ratio_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Erdos1099.sum_ratio_le

/-- info: 'ErdosSwarm.Erdos1099.ratio_sum_two_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Erdos1099.ratio_sum_two_lt

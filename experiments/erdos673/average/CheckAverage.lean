import ErdosSwarm

/-!
# Check: Erdős #673, `erdos_673.variants.average`

Restates the Formal Conjectures statement (FC 673.lean:73-74) through the root import, token for
token, and closes it from the module export and from the Results export. Also checks the pieces of
the proof on small instances:

* `∑_{k ≤ 6} τ(k) = 1 + 2 + 2 + 3 + 2 + 4 = 14 = 6 + 3 + 2 + 1 + 1 + 1 = ∑_{d ≤ 6} ⌊6 / d⌋`;
* Tao at `m = 2`: `τ(6) / 2 = 2 ≤ G 12`;
* the divisor-sum bound `6 (log 7 - 1) ≤ 14`, and the explicit average bound at `X = 12`
  (`⌊12 / 2⌋ + 1 = 7`, and `log 7 ≥ 1` because `e < 7`);
* the average eventually exceeds `100`.
-/

open ErdosSwarm.Erdos673

namespace Erdos673

open Filter

-- The upstream statement, token for token, from both exports.
example : Tendsto (fun X : ℕ ↦ (∑ n ∈ Finset.Icc 1 X, G n) / X) atTop atTop :=
  ErdosSwarm.Erdos673.average

example : Tendsto (fun X : ℕ ↦ (∑ n ∈ Finset.Icc 1 X, G n) / X) atTop atTop :=
  ErdosSwarm.Results.erdos_673_variants_average

end Erdos673

example : type_of% @_root_.Erdos673.erdos_673.variants.average :=
  ErdosSwarm.Results.erdos_673_variants_average

/-- Double counting at `Y = 6`: both sides are `14`. -/
example : ∑ k ∈ Finset.Icc 1 6, k.divisors.card = 14 ∧ ∑ d ∈ Finset.Icc 1 6, 6 / d = 14 :=
  ⟨by decide, by decide⟩

example : ∑ k ∈ Finset.Icc 1 6, k.divisors.card = ∑ d ∈ Finset.Icc 1 6, 6 / d :=
  sum_card_divisors 6

/-- Tao's bound at `m = 2`, `k = 6`: `τ(6) / 2 = 2 ≤ G 12`. -/
example : (2 : ℝ) ≤ _root_.Erdos673.G 12 := by
  have h := card_divisors_div_two_le_G_two_mul (k := 6) (by norm_num)
  have h6 : (6 : ℕ).divisors.card = 4 := by decide
  rw [h6] at h
  norm_num at h
  exact h

/-- `G` is nonnegative. -/
example (n : ℕ) : 0 ≤ _root_.Erdos673.G n := G_nonneg n

/-- `1 ≤ log 7`, since `e < 7`. -/
lemma one_le_log_seven : (1 : ℝ) ≤ Real.log 7 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

/-- The divisor-sum bound at `Y = 6`: `6 (log 7 - 1) ≤ 14`. -/
example : (6 : ℝ) * (Real.log 7 - 1) ≤ 14 := by
  have h := mul_log_sub_le_sum_card_divisors 6
  have h14 : ∑ k ∈ Finset.Icc 1 6, ((k.divisors.card : ℕ) : ℝ) = 14 := by
    rw [← Nat.cast_sum]
    norm_cast
  norm_num at h h14 ⊢
  linarith

/-- The explicit average bound at `X = 12`. -/
example : (Real.log 7 - 1) / 8 ≤ (∑ n ∈ Finset.Icc 1 12, _root_.Erdos673.G n) / 12 := by
  have h := log_sub_div_eight_le_average (X := 12) (by norm_num)
    (by norm_num; exact one_le_log_seven)
  norm_num at h
  exact h

/-- The average is eventually larger than `100`. -/
example : ∀ᶠ X : ℕ in Filter.atTop,
    (100 : ℝ) < (∑ n ∈ Finset.Icc 1 X, _root_.Erdos673.G n) / X :=
  ErdosSwarm.Results.erdos_673_variants_average.eventually_gt_atTop 100

/-- info: 'ErdosSwarm.Results.erdos_673_variants_average' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_673_variants_average
/-- info: 'ErdosSwarm.Erdos673.average' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos673.average
/-- info: 'ErdosSwarm.Erdos673.sum_card_divisors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos673.sum_card_divisors
/-- info: 'ErdosSwarm.Erdos673.log_sub_div_eight_le_average' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos673.log_sub_div_eight_le_average

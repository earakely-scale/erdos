import ErdosSwarm

/-!
# Check: Erdős #902, Erdős's upper bound `f(n) ≤ (log 2 + ε) n² 2ⁿ` eventually

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos902/upper/CheckErdos902Upper.lean`
-/

open Filter Asymptotics

namespace Erdos902

/-- FC 902.lean:151-152, restated token for token, proved by the module theorem. -/
example :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (f n : ℝ) ≤ (Real.log 2 + ε) * n ^ 2 * 2 ^ n :=
  ErdosSwarm.Erdos902.erdos_upper

/-- The same literal statement, proved by the Results export. -/
example :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (f n : ℝ) ≤ (Real.log 2 + ε) * n ^ 2 * 2 ^ n :=
  ErdosSwarm.Results.erdos_902_variants_erdos_upper

end Erdos902

/-- Both exports have the FC type. -/
example : type_of% @_root_.Erdos902.erdos_902.variants.erdos_upper :=
  ErdosSwarm.Erdos902.erdos_upper
example : type_of% @_root_.Erdos902.erdos_902.variants.erdos_upper :=
  ErdosSwarm.Results.erdos_902_variants_erdos_upper

open ErdosSwarm.Erdos902 Real Filter

/- ## The pieces at small `n` -/

/-- `two_pow_sub_one_le` at `n = 1`: `1 ≤ 2 e^(-1/2)`. -/
example : (2 : ℝ) ^ 1 - 1 ≤ 2 ^ 1 * exp (-(1 / 2 ^ 1)) := two_pow_sub_one_le 1

/-- The counting condition at `n = 1`, `m = 5`: `C(5,1) · 1⁴ = 5 < 16 = 2⁴`. -/
example : (5 : ℕ).choose 1 * (2 ^ 1 - 1) ^ (5 - 1) < 2 ^ (1 * (5 - 1)) := by decide

/-- `log 5 < 2`, since `5 < 2.718² < e²`. -/
lemma log_five_lt_two : log (5 : ℝ) < 2 := by
  rw [log_lt_iff_lt_exp (by norm_num), show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
  have := exp_one_gt_d9
  nlinarith

/-- The analytic hypothesis holds at `n = 1`, `m = 5`: `1 · log 5 < (5 - 1) / 2¹ = 2`. -/
lemma hyp_one_five : ((1 : ℕ) : ℝ) * log ((5 : ℕ) : ℝ) < (((5 : ℕ) : ℝ) - (1 : ℕ)) / 2 ^ 1 := by
  push_cast
  have := log_five_lt_two
  linarith

/-- `choose_mul_lt_of_log_lt` recovers the counting condition at `n = 1`, `m = 5`. -/
example : (5 : ℕ).choose 1 * (2 ^ 1 - 1) ^ (5 - 1) < 2 ^ (1 * (5 - 1)) :=
  choose_mul_lt_of_log_lt (by norm_num) (by norm_num) hyp_one_five

/-- `f_le_of_log_lt` at `n = 1`, `m = 5`: `f 1 ≤ 5` (FC's `f_one` has `f 1 = 3`). -/
example : Erdos902.f 1 ≤ 5 := f_le_of_log_lt (by norm_num) (by norm_num) hyp_one_five

/-- The analytic hypothesis is only sufficient: at `n = 1`, `m = 3` it fails (`log 3 ≥ 1`,
since `e < 3`), although `f 1 = 3`. -/
example : ¬ (((1 : ℕ) : ℝ) * log ((3 : ℕ) : ℝ) < (((3 : ℕ) : ℝ) - (1 : ℕ)) / 2 ^ 1) := by
  push_cast
  have h : (1 : ℝ) ≤ log 3 := by
    rw [le_log_iff_exp_le (by norm_num)]
    have := exp_one_lt_d9
    linarith
  linarith

/- ## The asymptotic statement -/

/-- `eventually_log_lt` at `ε = 1`: eventually `m = ⌊(log 2 + 1) n² 2ⁿ⌋` satisfies the
hypotheses of `f_le_of_log_lt`. -/
example : ∀ᶠ n : ℕ in atTop,
    let m := ⌊(log 2 + 1) * n ^ 2 * 2 ^ n⌋₊
    n ≤ m ∧ 0 < m ∧ n * log m < ((m : ℝ) - n) / 2 ^ n :=
  eventually_log_lt one_pos

/-- With the accepted Szekeres lower bound: `c n 2ⁿ ≤ f(n) ≤ (log 2 + 1) n² 2ⁿ` eventually. -/
example : ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    c * n * 2 ^ n ≤ (Erdos902.f n : ℝ) ∧ (Erdos902.f n : ℝ) ≤ (log 2 + 1) * n ^ 2 * 2 ^ n := by
  obtain ⟨c, hc, h⟩ := ErdosSwarm.Results.erdos_902_variants_szekeres_lower
  exact ⟨c, hc, h.and (ErdosSwarm.Results.erdos_902_variants_erdos_upper 1 one_pos)⟩

/-- info: 'ErdosSwarm.Erdos902.erdos_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Erdos902.erdos_upper
/--
info: 'ErdosSwarm.Results.erdos_902_variants_erdos_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ErdosSwarm.Results.erdos_902_variants_erdos_upper
/--
info: 'ErdosSwarm.Erdos902.f_le_of_log_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ErdosSwarm.Erdos902.f_le_of_log_lt
/--
info: 'ErdosSwarm.Erdos902.choose_mul_lt_of_log_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ErdosSwarm.Erdos902.choose_mul_lt_of_log_lt
/--
info: 'ErdosSwarm.Erdos902.eventually_log_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ErdosSwarm.Erdos902.eventually_log_lt
/--
info: 'ErdosSwarm.Erdos902.two_pow_sub_one_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ErdosSwarm.Erdos902.two_pow_sub_one_le

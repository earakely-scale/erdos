import ErdosSwarm

/-!
# Fixture for Erdős #264 `parts.i`

This file imports only the root (`import ErdosSwarm`). It checks that the Results entry has
exactly FC's type and that the literal FC statement follows from both exports. It also checks the
argument on small values. With `f n j = 1 / (2^n + j)`:
* `f 0 1 = 1/2` and `f 0 6 = 1/7`, so the range at `n = 0` is `5/14`, and `Ut 0 - Lt 0 ≥ 5/14`;
* the gap `f 0 1 - f 0 2 = 1/6` is at most the next range `f 1 1 - f 1 6 = 1/3 - 1/8 = 5/24`
  (`gap_le` at `n = 0`, `j = 1`);
* `Lt 0 ≤ 1/7 + 1/8 + 1/10 + 1/4 < 1` and `Ut 0 ≥ 1/2 + 1/3 + 1/5 = 31/30 > 1`
  (numerically `Lt 0 ≈ 0.5405` and `Ut 0 ≈ 1.2645`), so the greedy choice writes
  `1 = ∑ 1 / (2^n + b n)` with every `b n ∈ {1, …, 6}`.
-/

/-- The Results entry. -/
example : type_of% @_root_.Erdos264.erdos_264.parts.i :=
  ErdosSwarm.Results.erdos_264_parts_i

-- The literal FC statement (FC 264.lean:56, `namespace Erdos264`, `open Filter`,
-- `open scoped ENNReal Asymptotics`).

namespace Erdos264

open Filter

open scoped ENNReal Asymptotics

example : ¬IsIrrationalitySequence (2 ^ ·) :=
  ErdosSwarm.Erdos264.parts_i

example : ¬IsIrrationalitySequence (2 ^ ·) :=
  ErdosSwarm.Results.erdos_264_parts_i

end Erdos264

namespace Erdos264Fixture

open ErdosSwarm.Erdos264

example : f 0 1 = 1 / 2 ∧ f 0 6 = 1 / 7 := by
  unfold f; norm_num

/-- The range of `f 0` on `[1, 6]` is `5/14`, and the tails differ by at least that much. -/
example : (5 / 14 : ℝ) ≤ Ut 0 - Lt 0 := by
  have h := range_le 0
  have h1 : f 0 1 - f 0 6 = 5 / 14 := by unfold f; norm_num
  linarith

/-- `gap_le` at `n = 0`, `j = 1`: `1/2 - 1/3 = 1/6 ≤ 5/24 = 1/3 - 1/8`. -/
example : f 0 1 - f 0 2 = 1 / 6 ∧ f 1 1 - f 1 6 = 5 / 24 ∧
    f 0 1 - f 0 2 ≤ f (0 + 1) 1 - f (0 + 1) 6 := by
  refine ⟨by unfold f; norm_num, by unfold f; norm_num, gap_le 0 1 le_rfl⟩

/-- The smallest tail from `n = 3` is at most `∑_{k ≥ 3} 2^(-k) = 1/4`. -/
theorem Lt_three_le : Lt 3 ≤ 1 / 4 := by
  have hg : Summable fun k : ℕ => (1 / 2 : ℝ) ^ k * (1 / 2) ^ 3 :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  calc Lt 3 = ∑' k, f (k + 3) 6 := rfl
    _ ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ k * (1 / 2) ^ 3 :=
        (summable_tail 3 6).tsum_le_tsum (fun k => by rw [← pow_add]; exact f_le _ _) hg
    _ = 1 / 4 := by
        rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

/-- `Lt 0 ≤ 1/7 + 1/8 + 1/10 + 1/4 ≤ 1`. -/
theorem Lt_zero_le_one : Lt 0 ≤ 1 := by
  rw [Lt_succ, Lt_succ, Lt_succ]
  have h : f 0 6 + f 1 6 + f 2 6 = 1 / 7 + 1 / 8 + 1 / 10 := by unfold f; norm_num
  linarith [Lt_three_le]

/-- `Ut 0 ≥ 1/2 + 1/3 + 1/5 = 31/30 ≥ 1`. -/
theorem one_le_Ut_zero : 1 ≤ Ut 0 := by
  rw [Ut_succ, Ut_succ, Ut_succ]
  have h : f 0 1 + f 1 1 + f 2 1 = 31 / 30 := by unfold f; norm_num
  have h3 : 0 ≤ Ut 3 := tsum_nonneg fun k => (f_pos _ _).le
  linarith

/-- The greedy choice writes `1` as `∑ 1 / (2^n + b n)` with `b n ∈ {1, …, 6}`. -/
example : ∃ b : ℕ → ℕ, (∀ n, 1 ≤ b n ∧ b n ≤ 6) ∧
    HasSum (fun n => (1 : ℝ) / ((2 : ℝ) ^ n + b n)) 1 :=
  ⟨choice 1 ⟨Lt_zero_le_one, one_le_Ut_zero⟩, choice_mem 1 _, hasSum_choice 1 _⟩

end Erdos264Fixture

/-- info: 'ErdosSwarm.Erdos264.gap_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Erdos264.gap_le

/-- info: 'ErdosSwarm.Erdos264.exists_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Erdos264.exists_step

/-- info: 'ErdosSwarm.Erdos264.hasSum_choice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Erdos264.hasSum_choice

/-- info: 'ErdosSwarm.Erdos264.parts_i' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Erdos264.parts_i

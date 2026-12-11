import ErdosSwarm

/-!
# Fixture for Erdős #882 `greedy`

This file imports only the root (`import ErdosSwarm`). It checks that the Results entry has
exactly FC's type and that the literal FC statement follows from both exports. It evaluates the
comparison `logb 3 x ≤ logb 2 x` at `x = 9`, shows that it fails below `1` (at `x = 1/2`), and
evaluates `greedy_of_pos` at `n = 9`.
-/

open ErdosSwarm.Erdos882

/-- The Results entry. -/
example : type_of% @_root_.Erdos882.erdos_882.variants.greedy :=
  ErdosSwarm.Results.erdos_882_variants_greedy

-- The literal FC statement (FC 882.lean:152-153, `namespace Erdos882`).

namespace Erdos882

example : ∀ᶠ n : ℕ in Filter.atTop, (Real.logb 3 n - 1 : ℝ) ≤ (maxAntichainCard n : ℝ) :=
  ErdosSwarm.Erdos882.greedy

example : ∀ᶠ n : ℕ in Filter.atTop, (Real.logb 3 n - 1 : ℝ) ≤ (maxAntichainCard n : ℝ) :=
  ErdosSwarm.Results.erdos_882_variants_greedy

end Erdos882

/-- The comparison at `x = 9`: `logb 3 9 = 2 ≤ logb 2 9`. -/
example : Real.logb 3 9 = 2 ∧ (2 : ℝ) ≤ Real.logb 2 9 := by
  have h9 : Real.logb 3 9 = 2 := by
    rw [show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, Real.logb_pow]
    simp
  have := logb_three_le_logb_two (x := 9) (by norm_num)
  exact ⟨h9, by linarith⟩

/-- The hypothesis `1 ≤ x` is needed: at `x = 1/2`, `logb 2 x = -1 < logb 3 x`. -/
example : Real.logb 2 (1 / 2) < Real.logb 3 (1 / 2) := by
  have h2 : Real.logb 2 (1 / 2) = -1 := by
    rw [one_div, Real.logb_inv]
    simp
  have h3 : Real.logb 3 (1 / 3) = -1 := by
    rw [one_div, Real.logb_inv]
    simp
  have : Real.logb 3 (1 / 3) < Real.logb 3 (1 / 2) :=
    Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  linarith

/-- `greedy_of_pos` at `n = 9` gives `1 < maxAntichainCard 9`. -/
example : (1 : ℝ) < Erdos882.maxAntichainCard 9 := by
  have := greedy_of_pos 9 (by norm_num)
  have h9 : Real.logb 3 ((9 : ℕ) : ℝ) = 2 := by
    rw [show ((9 : ℕ) : ℝ) = 3 ^ (2 : ℕ) by norm_num, Real.logb_pow]
    simp
  rw [h9] at this
  linarith

/-- info: 'ErdosSwarm.Erdos882.logb_three_le_logb_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms logb_three_le_logb_two
/-- info: 'ErdosSwarm.Erdos882.greedy_of_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms greedy_of_pos
/-- info: 'ErdosSwarm.Erdos882.greedy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms greedy
/-- info: 'ErdosSwarm.Results.erdos_882_variants_greedy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Results.erdos_882_variants_greedy

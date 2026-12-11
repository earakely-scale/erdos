import ErdosSwarm

/-!
# Root-import checks for Erdős #290
-/

namespace Erdos290

/-- The verbatim FC statement, from the Results export. -/
example : ∀ a : ℕ, 1 ≤ a → ∃ b : ℕ, a < b ∧ harmonicDen a (b + 1) < harmonicDen a b :=
  ErdosSwarm.Results.erdos_290

example : type_of% @_root_.Erdos290.erdos_290 := ErdosSwarm.Erdos290.erdos_290

/-- Instance `a = 2, b = 5`: `1/2 + 1/3 + 1/4 + 1/5 = 77/60` and adding `1/6` gives `29/20`. -/
example : harmonicBlock 2 5 = 77 / 60 ∧ harmonicBlock 2 6 = 29 / 20 := by
  constructor <;> simp [harmonicBlock, Finset.sum_Icc_succ_top] <;> norm_num

example : harmonicDen 2 6 = 20 ∧ harmonicDen 2 5 = 60 := by
  have h5 : harmonicBlock 2 5 = 77 / 60 := by
    simp [harmonicBlock, Finset.sum_Icc_succ_top]; norm_num
  have h6 : harmonicBlock 2 6 = 29 / 20 := by
    simp [harmonicBlock, Finset.sum_Icc_succ_top]; norm_num
  simp only [harmonicDen, h5, h6]
  constructor <;> norm_num [Rat.den_div_eq_of_coprime]

/-- The same instance in the shape of the FC conclusion: `a = 2 < b = 5` and the denominator
drops from `60` to `20`. -/
example : 2 < 5 ∧ harmonicDen 2 (5 + 1) < harmonicDen 2 5 := by
  have h5 : harmonicBlock 2 5 = 77 / 60 := by
    simp [harmonicBlock, Finset.sum_Icc_succ_top]; norm_num
  have h6 : harmonicBlock 2 6 = 29 / 20 := by
    simp [harmonicBlock, Finset.sum_Icc_succ_top]; norm_num
  refine ⟨by norm_num, ?_⟩
  simp only [harmonicDen, show (5 + 1 : ℕ) = 6 from rfl, h5, h6]
  norm_num [Rat.den_div_eq_of_coprime]

/-- The unique-maximum valuation lemma, at an instance: `v₂(1/3 + 1/4 + 1/5) = -2`. -/
example : padicValRat 2 (∑ n ∈ Finset.Icc (3 : ℕ) 5, ((n : ℕ) : ℚ)⁻¹) = -2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h4 : padicValNat 2 4 = 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, padicValNat.prime_pow]
  rw [ErdosSwarm.Erdos290.padicValRat_sum_inv_of_unique (x := 4) (by simp; omega)
    (by simp) (by
      intro n hn hne
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hn
      rw [h4]
      interval_cases n
      · rw [padicValNat.eq_zero_of_not_dvd (by decide)]; norm_num
      · exact absurd rfl hne
      · rw [padicValNat.eq_zero_of_not_dvd (by decide)]; norm_num)]
  rw [h4]
  rfl

end Erdos290

/-- info: 'ErdosSwarm.Erdos290.erdos_290' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos290.erdos_290

/-- info: 'ErdosSwarm.Results.erdos_290' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_290

/-- info: 'ErdosSwarm.Erdos290.padicValRat_sum_inv_of_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos290.padicValRat_sum_inv_of_unique

/-- info: 'ErdosSwarm.Erdos290.den_dvd_of_padicValRat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos290.den_dvd_of_padicValRat

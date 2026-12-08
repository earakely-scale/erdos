import ErdosSwarm

/-! Root-import checks for the positive-lower-density bound in Erdős problem 28. -/

open AdditiveCombinatorics Filter ErdosSwarm.Erdos28
open scoped Pointwise

example (A : Set ℕ) (h : ∀ᶠ n : ℕ in atTop, sumRep A n ≤ 3) :
    (A + A).lowerDensity = 0 :=
  lowerDensity_add_self_eq_zero_of_eventually_sumRep_le_three A h

example (A : Set ℕ) (h : 0 < (A + A).lowerDensity) :
    ∃ᶠ n : ℕ in atTop, 4 ≤ sumRep A n :=
  frequently_four_le_sumRep_of_pos_lowerDensity A h

example (A : Set ℕ) (h : 0 < (A + A).lowerDensity) :
    4 ≤ limsup (fun n : ℕ => (sumRep A n : ℕ∞)) atTop :=
  four_le_limsup_sumRep_of_pos_lowerDensity A h

example : ((∅ : Set ℕ) + ∅).lowerDensity = 0 := by
  apply lowerDensity_add_self_eq_zero_of_eventually_sumRep_le_three
  exact .of_forall fun n => by simp [sumRep_def]

-- Specializing to density one recovers the bound for cofinite sumsets.
example (A : Set ℕ) (h : (A + A)ᶜ.Finite) :
    4 ≤ limsup (fun n : ℕ => (sumRep A n : ℕ∞)) atTop := by
  have hden : (A + A).HasDensity 1 := by
    apply ErdosSwarm.Erdos955.hasDensity_of_agree_off (B := Set.univ)
      Set.HasDensity.univ (Nat.hasDensity_zero_of_finite h)
    intro n hn
    simpa using hn
  have hlower : (A + A).lowerDensity = 1 := hden.liminf_eq
  exact four_le_limsup_sumRep_of_pos_lowerDensity A (by rw [hlower]; norm_num)

private def evens : Set ℕ := {n | Even n}

private theorem evens_add_evens : evens + evens = evens := by
  ext n
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact Even.add ha hb
  · intro hn
    exact Set.mem_add.mpr ⟨0, ⟨0, rfl⟩, n, hn, zero_add n⟩

-- The even sumset has positive lower density and omits every odd number.
example : (evens + evens)ᶜ.Infinite ∧ (evens + evens).lowerDensity = 1 / 2 ∧
    ∃ᶠ n : ℕ in atTop, 4 ≤ sumRep evens n := by
  have hlower : (evens + evens).lowerDensity = 1 / 2 := by
    rw [evens_add_evens]
    exact Nat.hasDensity_even.liminf_eq
  refine ⟨?_, hlower, frequently_four_le_sumRep_of_pos_lowerDensity evens (by rw [hlower]; norm_num)⟩
  rw [evens_add_evens]
  refine Set.infinite_of_forall_exists_gt fun n => ⟨2 * n + 1, ?_, by omega⟩
  change ¬ Even (2 * n + 1)
  simp

#print axioms ErdosSwarm.IsWeakSidon.card_filter_add_mem_le_two
#print axioms lowerDensity_add_self_eq_zero_of_eventually_sumRep_le_three
#print axioms frequently_four_le_sumRep_of_pos_lowerDensity
#print axioms four_le_limsup_sumRep_of_pos_lowerDensity

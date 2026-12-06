import ErdosSwarm

/-! Root-import checks for the upper Buck density of aliquot preimages and ranges. -/

namespace CheckUpperBuckDensity

open ErdosSwarm.Erdos955
open _root_.Erdos955 (s)

example (A : Set ℕ) :
    A.upperDensity ≤ upperBuckDensity A ∧ upperBuckDensity A ≤ 1 :=
  ⟨upperDensity_le_upperBuckDensity A, upperBuckDensity_le_one A⟩

example (A : Set ℕ) : upperBuckDensity A = 0 ↔ HasBuckDensityZero A :=
  upperBuckDensity_eq_zero_iff

example (A : Set ℕ) : upperBuckDensity (s^[0] ⁻¹' A) = upperBuckDensity A := rfl

example (k : ℕ) : upperBuckDensity (Set.range (s^[k])) = 1 :=
  upperBuckDensity_range_iterate_s k

private def oneModFive : Set ℕ := {n | (n : ZMod 5) = 1}

-- Reflection changes the residue class but preserves the density of its preimage.
example : upperBuckDensity oneModFive = 1 / 5 ∧
    upperBuckDensity (s ⁻¹' oneModFive) = 1 / 5 := by
  have hper : Function.Periodic (· ∈ oneModFive) 5 := fun n => by
    change (((n + 5 : ℕ) : ZMod 5) = 1) = ((n : ZMod 5) = 1)
    rw [Nat.cast_add, ZMod.natCast_self, add_zero]
  have hd : oneModFive.HasDensity (1 / 5) := by
    simpa [oneModFive] using hasDensity_natCast_residues (by decide : 0 < 5) ({1} : Set (ZMod 5))
  have h := upperBuckDensity_eq_of_periodic (by decide) hper hd
  have hs : (s ⁻¹' oneModFive).HasDensity (1 / 5) :=
    hasDensity_aliquot_of_periodic (by decide) hper hd
  exact ⟨h, le_antisymm ((upperBuckDensity_preimage_s_le _).trans_eq h)
    (hs.limsup_eq.symm.le.trans (upperDensity_le_upperBuckDensity _))⟩

-- At 4 the actual aliquot value deviates from the predicted residue 1.
example : s 4 = 3 ∧ -(4 : ZMod 5) = 1 ∧ (s 4 : ZMod 5) ≠ 1 := by decide +kernel

-- The complement of the untouchables has upper Buck density one, even though
-- the untouchables themselves have positive lower natural density.
example : upperBuckDensity {n : ℕ | n.IsUntouchable}ᶜ = 1 := by
  simpa only [setOf_isUntouchable_eq_compl_range_s, compl_compl, Function.iterate_one] using
    upperBuckDensity_range_iterate_s 1

example : (3 / 50 : ℝ) ≤ upperBuckDensity {n : ℕ | n.IsUntouchable} ∧
    upperBuckDensity (s ⁻¹' {n : ℕ | n.IsUntouchable}) = 0 := by
  exact ⟨three_div_50_le_upperBuckDensity_untouchable, by
    rw [preimage_untouchable_eq_empty, upperBuckDensity_empty]⟩

#print axioms upperBuckDensity_eq_zero_iff
#print axioms upperBuckDensity_preimage_iterate_s_le
#print axioms upperBuckDensity_range_iterate_s
#print axioms upperBuckDensity_preimage_untouchable_lt

end CheckUpperBuckDensity

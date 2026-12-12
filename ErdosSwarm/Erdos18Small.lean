import FormalConjectures.ErdosProblems.«18»

/-!
# The value of `practicalH` at 56

The eight divisors of 56 give 256 subsets to check. Every target from 1 through 56
occurs as the sum of at most five divisors. The target 55 attains that bound.
-/

namespace ErdosSwarm.Erdos18

private theorem covers_fiftysix : ∀ m ∈ Finset.Icc 1 56,
    ∃ B ∈ (Nat.divisors 56).powerset, B.card ≤ 5 ∧ (∑ d ∈ B, d) = m := by
  decide +kernel

/-- Every representation of 55 as a sum of distinct divisors of 56 uses at least five. -/
theorem five_le_card {B : Finset ℕ} (hB : B ⊆ Nat.divisors 56) (hsum : (∑ d ∈ B, d) = 55) :
    5 ≤ B.card := by
  have lower : ∀ C ∈ (Nat.divisors 56).powerset, (∑ d ∈ C, d) = 55 → 5 ≤ C.card := by
    decide +kernel
  exact lower B (Finset.mem_powerset.mpr hB) hsum

/-- Among the targets from 1 through 56, the largest minimum representation size is five. -/
theorem practicalH_fiftysix : type_of% @_root_.Erdos18.practicalH_fiftysix := by
  unfold _root_.Erdos18.practicalH
  apply le_antisymm
  · apply Finset.sup_le
    intro m hm
    obtain ⟨B, hB, hcard, hsum⟩ := covers_fiftysix m hm
    refine le_trans (b := B.card) (Nat.sInf_le ?_) hcard
    exact ⟨B, Finset.mem_powerset.mp hB, rfl, B, Set.Subset.rfl, hsum.symm⟩
  · have h55 : 55 ∈ Finset.Icc 1 56 := by decide
    refine le_trans ?_ (Finset.le_sup h55)
    apply le_csInf
    · let B : Finset ℕ := {1, 4, 8, 14, 28}
      exact ⟨B.card, B, by decide, rfl, B, Set.Subset.rfl, by decide⟩
    · rintro k ⟨D, hD, rfl, B, hB, hsum⟩
      have hBD : B ⊆ D := Finset.coe_subset.mp hB
      exact (five_le_card (hBD.trans hD) hsum.symm).trans (Finset.card_le_card hBD)

end ErdosSwarm.Erdos18

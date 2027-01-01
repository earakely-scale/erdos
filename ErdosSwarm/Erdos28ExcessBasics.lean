import ErdosSwarm.Erdos28DigitDensity
import ErdosSwarm.Erdos28RepresentationExcess

/-!
# Basic bounds for representation excess in Erdős Problem 28

An integer with `r` ordered representations contributes `r * (r - 2)` to the excess
mass, with subtraction in ℕ. The weight vanishes for `r ≤ 2` and grows with `r`.
These finite estimates do not decide #28.
-/

namespace ErdosSwarm.Erdos28

open AdditiveCombinatorics Finset
open scoped Classical

/-- The mass vanishes precisely when each sum below the cutoff has at most two representations. -/
theorem representationExcessMass_eq_zero_iff (A : Set ℕ) (X : ℕ) :
    representationExcessMass A X = 0 ↔ ∀ s < X, sumRep A s ≤ 2 := by
  simp only [representationExcessMass, sum_eq_zero_iff, mem_range, mul_eq_zero]
  exact forall_congr' fun s => forall_congr' fun _ => by omega

/-- Enlarging the set of summands can only increase the excess mass. -/
theorem representationExcessMass_mono_set {A B : Set ℕ} (h : A ⊆ B) (X : ℕ) :
    representationExcessMass A X ≤ representationExcessMass B X := by
  refine sum_le_sum fun s _ => ?_
  have hs := Erdos28Windows.sumRep_mono_set h s
  exact Nat.mul_le_mul hs (Nat.sub_le_sub_right hs 2)

/-- A uniform cap on the representation counts bounds each of the `X` contributions. -/
theorem representationExcessMass_le_of_cap (A : Set ℕ) {M X : ℕ}
    (h : ∀ s < X, sumRep A s ≤ M) :
    representationExcessMass A X ≤ X * (M * (M - 2)) := by
  calc
    representationExcessMass A X ≤ (range X).card • (M * (M - 2)) := by
      refine sum_le_card_nsmul _ _ _ fun s hs => ?_
      have hle := h s (mem_range.mp hs)
      exact Nat.mul_le_mul hle (Nat.sub_le_sub_right hle 2)
    _ = X * (M * (M - 2)) := by rw [card_range, smul_eq_mul]

end ErdosSwarm.Erdos28

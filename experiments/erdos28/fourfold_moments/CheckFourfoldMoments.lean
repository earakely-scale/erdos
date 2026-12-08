import ErdosSwarm

/-! # Fourfold square mass and cubic means at strict cutoffs -/

open AdditiveCombinatorics ErdosSwarm.Erdos28 Filter Finset
open scoped Pointwise

variable (A : Set ℕ) (hA : (A + A)ᶜ.Finite)

example : ∀ᶠ X : ℕ in atTop, (X : ℝ) ≤
    12 * ((∑ s ∈ (range X).filter (fun s => 4 ≤ sumRep A s), sumRep A s ^ 2 : ℕ) : ℝ) +
      108 * Real.sqrt X + 5 :=
  eventually_le_fourfoldSquareMass A hA

example (c : ℝ) (hc : c < 1 / 12) : ∀ᶠ X : ℕ in atTop,
    c ≤ ((∑ s ∈ (range X).filter (fun s => 4 ≤ sumRep A s), sumRep A s ^ 2 : ℕ) : ℝ) / X :=
  eventually_le_fourfoldSquareMass_div A hA hc

example (M : ℕ) (hM : 0 < M) (hcap : ∀ s, sumRep A s ≤ M) :
    1 / (12 * (M : ℝ) ^ 2) ≤ {s : ℕ | 4 ≤ sumRep A s}.lowerDensity :=
  one_div_twelve_mul_sq_le_lowerDensity_four_le_sumRep A hA hM hcap

example (hzero : {s : ℕ | 4 ≤ sumRep A s}.HasDensity 0) :
    Tendsto (fun X : ℕ => ((∑ s ∈ range X, sumRep A s ^ 3 : ℕ) : ℝ) / X) atTop atTop :=
  tendsto_cubic_mean_of_fourfold_density_zero A hA hzero

example : Tendsto
    (fun X : ℕ => ((∑ s ∈ range X, sumRep digitalBasis s ^ 3 : ℕ) : ℝ) / X) atTop atTop :=
  tendsto_cubic_mean_digitalBasis

-- At cutoff five the ordered counts for this prefix are 1, 2, 3, 4, 3.
-- Only 4 contributes to the fourfold square mass, and all five enter the cubic mean.
example : let S : Finset ℕ := {0, 1, 2, 3}
    fourfoldSquareMass (S : Set ℕ) 5 = 16 ∧
      ((∑ s ∈ range 5, sumRep (S : Set ℕ) s ^ 3 : ℕ) : ℝ) / 5 = 127 / 5 := by
  dsimp only
  unfold fourfoldSquareMass
  simp_rw [sumRep_eq_twice_strictSumCount]
  exact ⟨by decide, by congr 1⟩

#print axioms eventually_le_fourfoldSquareMass
#print axioms eventually_le_fourfoldSquareMass_div
#print axioms one_div_twelve_mul_sq_le_lowerDensity_four_le_sumRep
#print axioms tendsto_cubic_mean_of_fourfold_density_zero
#print axioms tendsto_cubic_mean_digitalBasis

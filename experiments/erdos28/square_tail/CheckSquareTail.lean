import ErdosSwarm

/-! # Square mass above fixed and moving representation thresholds -/

open AdditiveCombinatorics ErdosSwarm.Erdos28 Filter Finset
open scoped Classical Pointwise Topology

example (A : Set ℕ) (X : ℕ) :
    2 * X + (∑ s ∈ range X, (sumRep A s - 2)) =
      (∑ s ∈ range X, sumRep A s) + 2 * ((range X).filter (fun s => sumRep A s = 0)).card +
        ((range X).filter (fun s => sumRep A s = 1)).card :=
  sumRep_excess_balance A X

example (A : Set ℕ) (X R : ℕ) :
    representationExcessMass A X + 2 * R * X ≤
      (∑ s ∈ (range X).filter (fun s => R ≤ sumRep A s), sumRep A s ^ 2) +
        R * ((∑ s ∈ range X, sumRep A s) +
          2 * ((range X).filter (fun s => sumRep A s = 0)).card +
          ((range X).filter (fun s => sumRep A s = 1)).card) :=
  excessMass_le_squareTail_add_first A X R

example (A : Set ℕ) (hA : (A + A)ᶜ.Finite) :
    ∀ᶠ X : ℕ in atTop, ∀ R : ℕ, let M := ∑ s ∈ range X, sumRep A s
      (1 / 3 : ℝ) ≤ (representationSquareTail A X R : ℝ) / X +
        R * ((M : ℝ) / X - 2 + (2 * ((A + A)ᶜ.ncard : ℝ) + Real.sqrt M) / X) :=
  eventually_one_third_le_squareTail_add_first_mean A hA

example (A : Set ℕ) (hA : (A + A)ᶜ.Finite) {X R : ℕ → ℕ} (hX : Tendsto X atTop atTop)
    (hmean : Tendsto (fun j => ((∑ s ∈ range (X j), sumRep A s : ℕ) : ℝ) / X j) atTop (𝓝 2))
    (hgap : Tendsto (fun j => (R j : ℝ) *
      (((∑ s ∈ range (X j), sumRep A s : ℕ) : ℝ) / X j - 2)) atTop (𝓝 0))
    (hscale : Tendsto (fun j => (R j : ℝ) / Real.sqrt (X j)) atTop (𝓝 0))
    {c : ℝ} (hc : c < 1 / 3) :
    ∀ᶠ j in atTop, c ≤ (representationSquareTail A (X j) (R j) : ℝ) / X j :=
  eventually_le_squareTail_div_of_first_mean_tendsto_two A hA hX hmean hgap hscale hc

-- The fixed threshold four recovers the square mass on fourfold sums.
example (A : Set ℕ) (hA : (A + A)ᶜ.Finite) {X : ℕ → ℕ} (hX : Tendsto X atTop atTop)
    (hmean : Tendsto (fun j => ((∑ s ∈ range (X j), sumRep A s : ℕ) : ℝ) / X j) atTop (𝓝 2))
    {c : ℝ} (hc : c < 1 / 3) :
    ∀ᶠ j in atTop, c ≤ (fourfoldSquareMass A (X j) : ℝ) / X j :=
  eventually_le_fixed_squareTail_div_of_first_mean_tendsto_two A hA hX hmean 4 hc

-- At the fourth-power cutoffs the moving threshold j has scale j / √(j⁴) = 1 / j.
example (A : Set ℕ) (hA : (A + A)ᶜ.Finite)
    (hmean : Tendsto (fun j : ℕ => ((∑ s ∈ range (j ^ 4), sumRep A s : ℕ) : ℝ) / (j ^ 4 : ℕ))
      atTop (𝓝 2))
    (hgap : Tendsto (fun j : ℕ => (j : ℝ) *
      (((∑ s ∈ range (j ^ 4), sumRep A s : ℕ) : ℝ) / (j ^ 4 : ℕ) - 2)) atTop (𝓝 0))
    {c : ℝ} (hc : c < 1 / 3) :
    ∀ᶠ j : ℕ in atTop, c ≤ (representationSquareTail A (j ^ 4) j : ℝ) / (j ^ 4 : ℕ) := by
  have hX : Tendsto (fun j : ℕ => j ^ 4) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_self_pow (by decide : 4 ≠ 0) j) tendsto_id
  apply eventually_le_squareTail_div_of_first_mean_tendsto_two A hA hX hmean hgap _ hc
  apply (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).congr'
  filter_upwards [eventually_gt_atTop 0] with j hj
  have hpos : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
  push_cast
  rw [show (j : ℝ) ^ 4 = ((j : ℝ) ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
  field_simp

example (A : Set ℕ) (R : ℕ) :
    representationSquareTail A 0 R = 0 ∧ representationExcessMass A 0 = 0 := by
  simp [representationSquareTail, representationExcessMass]

-- Below ten the counts for [0,5) are 1,2,3,4,5,4,3,2,1,0. A count at the threshold contributes.
private def five : Finset ℕ := range 5

example : representationSquareTail (five : Set ℕ) 10 4 = 57 ∧
    representationSquareTail (five : Set ℕ) 10 5 = 25 ∧
    representationSquareTail (five : Set ℕ) 10 6 = 0 ∧
    representationExcessMass (five : Set ℕ) 10 = 37 ∧
    (∑ s ∈ range 10, (sumRep (five : Set ℕ) s - 2)) = 9 := by
  unfold representationSquareTail representationExcessMass
  simp_rw [sumRep_eq_twice_strictSumCount]
  decide

#print axioms representationSquareTail_four
#print axioms sumRep_excess_balance
#print axioms excessMass_le_squareTail_add_first
#print axioms eventually_one_third_le_squareTail_add_first_mean
#print axioms eventually_le_squareTail_div_of_first_mean_tendsto_two
#print axioms eventually_le_fixed_squareTail_div_of_first_mean_tendsto_two

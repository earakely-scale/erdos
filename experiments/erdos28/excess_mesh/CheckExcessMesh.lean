import ErdosSwarm

/-! The shifted mesh at its boundary cases and at the certified twenty-block cutoff. -/

open AdditiveCombinatorics ErdosSwarm.Erdos28 Filter Finset
open scoped Pointwise

example (q j : ℕ) (c : ℝ) :
    excessMeshProfile q c j = if j = 0 then 0 else Real.sqrt (2 * (j : ℝ) / q + c) := rfl

example (q : ℕ) (c : ℝ) :
    excessMeshCoeff q c = ∑ j ∈ range q,
      (excessMeshProfile q c (j + 1) - excessMeshProfile q c j) * excessMeshProfile q c (q - j) := rfl

example (A : Set ℕ) {q : ℕ} (hq : 0 < q) {b c : ℝ} (hc : 0 ≤ c)
    (hcoeff : excessMeshCoeff q c < b)
    (hmean : ∀ d : ℝ, d < b → ∀ᶠ n : ℕ in atTop,
      d ≤ ((∑ s ∈ range n, sumRep A s : ℕ) : ℝ) / n) :
    ∀ᶠ X : ℕ in atTop, c ≤ (representationExcessMass A X : ℝ) / X :=
  eventually_le_excessMass_div_of_mesh_mean A hq hc hcoeff hmean

example (A : Set ℕ) (hA : (A + A)ᶜ.Finite) {q : ℕ} (hq : 0 < q)
    {c : ℝ} (hc : 0 ≤ c) (hcoeff : excessMeshCoeff q c < 2) :
    ∀ᶠ X : ℕ in atTop, c ≤ (representationExcessMass A X : ℝ) / X :=
  eventually_le_excessMass_div_of_mesh A hA hq hc hcoeff

-- The first point is an empty prefix even for a positive shift.
example (q : ℕ) : excessMeshProfile q (3 / 10) 0 = 0 := by simp [excessMeshProfile]

-- At one block the square of the single positive endpoint is the entire area.
example (c : ℝ) (hc : 0 ≤ c) : excessMeshCoeff 1 c = 2 + c := by
  simpa [excessMeshCoeff, prefixMeshSum, excessMeshProfile] using
    Real.mul_self_sqrt (show 0 ≤ 2 + c by positivity)

example (q : ℕ) : excessMeshCoeff q 0 = 2 / q * meshCoeff q :=
  excessMeshCoeff_zero_shift q

example : excessMeshCoeff 2 0 = 2 * Real.sqrt 2 - 1 := by
  norm_num [excessMeshCoeff, prefixMeshSum, sum_range_succ, excessMeshProfile]
  ring

example : excessMeshCoeff 20 (3 / 10) < 2 :=
  excessMeshCoeff_twenty_le.trans_lt (by norm_num)

example (A : Set ℕ) (hA : (A + A)ᶜ.Finite) :
    ∀ᶠ X : ℕ in atTop, 3 / 10 ≤ (representationExcessMass A X : ℝ) / X :=
  eventually_three_tenths_le_excessMass_div A hA

example : ∀ᶠ X : ℕ in atTop, 3 / 10 ≤ (representationExcessMass digitalBasis X : ℝ) / X :=
  eventually_three_tenths_le_excessMass_div digitalBasis (by simp [digitalBasis_add_self])

#print axioms prefixMeshSum
#print axioms prefixMeshSum_mono
#print axioms sum_sumRep_le_prefixMeshSum
#print axioms excessMeshProfile
#print axioms excessMeshCoeff
#print axioms excessMeshProfile_zero
#print axioms excessMeshProfile_nonneg
#print axioms excessMeshProfile_mono
#print axioms excessMeshCoeff_zero_shift
#print axioms eventually_le_excessMass_div_of_mesh_mean
#print axioms eventually_le_excessMass_div_of_mesh
#print axioms excessMeshCoeff_twenty_le
#print axioms eventually_three_tenths_le_excessMass_div

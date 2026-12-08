import ErdosSwarm

/-! The exact staircase at shift one third and its single-slope comparison. -/

open AdditiveCombinatorics ErdosSwarm.Erdos28 Filter Finset
open scoped Pointwise

-- Check the empty prefix, both changes of multiplicity and the last endpoint.
example : [0, 1, 8, 9, 24, 25, 144].map oneThirdMeshNumerator =
    [0, 4473, 6929, 7142, 9798, 9900, 18331] := by decide +kernel

example (j : ℕ) (hj : 0 < j) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3 ∧ ((k : ℝ) + 1) * j / 144 + (1 / 3 : ℝ) / k ≤
      ((oneThirdMeshNumerator j : ℝ) / 12000) ^ 2 :=
  oneThirdMeshProfile_endpoint hj

example :
    (∑ j ∈ range 144, (oneThirdMeshProfile (j + 1) - oneThirdMeshProfile j) *
      oneThirdMeshProfile (144 - j)) = 3838499 / 1920000 ∧
    (3838499 / 1920000 : ℝ) < 2 :=
  ⟨oneThirdMeshProfile_sum, by norm_num⟩

example : excessMeshLimit (1 / 3) = Real.sqrt 7 / 3 + (4 / 3) * Real.arcsin (3 / 4) := by
  norm_num [excessMeshLimit, Real.sqrt_div]

example : 2 < excessMeshLimit (1 / 3) := two_lt_excessMeshLimit_one_third

example (A : Set ℕ) (hA : (A + A)ᶜ.Finite) :
    ∀ᶠ X : ℕ in atTop, 1 / 3 ≤ (representationExcessMass A X : ℝ) / X :=
  eventually_one_third_le_excessMass_div A hA

-- Clear denominators and spell out the weighted excess using natural subtraction.
example (A : Set ℕ) (hA : (A + A)ᶜ.Finite) :
    ∀ᶠ X : ℕ in atTop, X ≤ 3 * ∑ s ∈ range X, sumRep A s * (sumRep A s - 2) := by
  filter_upwards [eventually_one_third_le_excessMass_div A hA, eventually_gt_atTop 0] with X hx hX
  have h := (le_div_iff₀ (Nat.cast_pos.mpr hX : (0 : ℝ) < X)).mp hx
  change X ≤ 3 * representationExcessMass A X
  exact_mod_cast (show (X : ℝ) ≤ 3 * (representationExcessMass A X : ℝ) by linarith only [h])

#print axioms oneThirdMeshProfile_endpoint
#print axioms oneThirdMeshProfile_sum
#print axioms two_lt_excessMeshLimit_one_third
#print axioms eventually_one_third_le_excessMass_div

import ErdosSwarm

/-! # Prefix energy at integer multiplicities for Erdős problem 28 -/

open AdditiveCombinatorics ErdosSwarm.Erdos28 Filter Finset
open ErdosSwarm.Erdos530Gap (differenceStarts)
open scoped Pointwise

example (k d : ℕ) : k * d ≤ d.choose 2 + (k + 1).choose 2 :=
  mul_le_choose_two_add_choose_succ k d

example {A : Set ℕ} {S : Finset ℕ} {N : ℕ} (hS : S ⊆ range N) (hA : (S : Set ℕ) ⊆ A) :
    4 * (∑ d ∈ Ico 1 N, (differenceStarts S d).card.choose 2) ≤
      representationExcessMass A (2 * N) + S.card :=
  four_mul_sum_choose_differenceStarts_le_excessMass hS hA

example (A : Set ℕ) (N k : ℕ) :
    2 * k * (prefixCount A N) ^ 2 ≤ 2 * k * (k + 1) * (N - 1) +
      (2 * k + 1) * prefixCount A N + representationExcessMass A (2 * N) :=
  mul_prefixCount_sq_le_representationExcessMass A N k

example (A : Set ℕ) (N : ℕ) : 2 * (prefixCount A N) ^ 2 ≤
    4 * (N - 1) + 3 * prefixCount A N + representationExcessMass A (2 * N) := by
  simpa using mul_prefixCount_sq_le_representationExcessMass A N 1

example (A : Set ℕ) (N : ℕ) : 4 * (prefixCount A N) ^ 2 ≤
    12 * (N - 1) + 5 * prefixCount A N + representationExcessMass A (2 * N) := by
  simpa using mul_prefixCount_sq_le_representationExcessMass A N 2

example (A : Set ℕ) (k : ℕ) :
    2 * k * (prefixCount A 0) ^ 2 ≤ representationExcessMass A 0 := by
  simpa only [Nat.zero_sub, Nat.mul_zero, prefixCount_zero, zero_pow (by decide : 2 ≠ 0),
    Nat.zero_add] using mul_prefixCount_sq_le_representationExcessMass A 0 k

example (A : Set ℕ) (hA : (A + A)ᶜ.Finite) {q : ℕ} (hq : 0 < q) {c : ℝ} (hc : 0 ≤ c)
    (f : ℕ → ℝ) (hf : Monotone f) (hzero : f 0 = 0)
    (hend : ∀ j : ℕ, 1 ≤ j → j ≤ q →
      ∃ k : ℕ, 0 < k ∧ ((k : ℝ) + 1) * j / q + c / k ≤ (f j) ^ 2)
    (hcoeff : prefixMeshSum q f < 2) :
    ∀ᶠ X : ℕ in atTop, c ≤ (representationExcessMass A X : ℝ) / X :=
  eventually_le_excessMass_div_of_multiplicity_mesh A hA hq hc ⟨hf, hzero, hend⟩ hcoeff

example (A : Set ℕ) {q : ℕ} (hq : 0 < q) {b c : ℝ} (hc : 0 ≤ c)
    (f : ℕ → ℝ) (hf : Monotone f) (hzero : f 0 = 0)
    (hend : ∀ j : ℕ, 1 ≤ j → j ≤ q →
      ∃ k : ℕ, 0 < k ∧ ((k : ℝ) + 1) * j / q + c / k ≤ (f j) ^ 2)
    (hcoeff : prefixMeshSum q f < b)
    (hmean : ∀ d : ℝ, d < b → ∀ᶠ n : ℕ in atTop,
      d ≤ ((∑ s ∈ range n, sumRep A s : ℕ) : ℝ) / n) :
    ∀ᶠ X : ℕ in atTop, c ≤ (representationExcessMass A X : ℝ) / X :=
  eventually_le_excessMass_div_of_multiplicity_mesh_mean A hq hc ⟨hf, hzero, hend⟩ hcoeff hmean

-- Numerators of a nine-block envelope with common denominator 22.
private def height : ℕ → ℕ
  | 0 => 0
  | 1 => 15
  | 2 => 19
  | j + 3 => min (22 + 2 * j) 33

private noncomputable def ordinate (j : ℕ) : ℝ := (height j : ℝ) / 22

-- Multiplicity one fails at the first endpoint and multiplicity two fails at the last.
example : (ordinate 1) ^ 2 < 2 * (1 : ℝ) / 9 + 1 / 4 ∧
    (ordinate 9) ^ 2 < 3 * (9 : ℝ) / 9 + (1 / 4) / 2 := by
  norm_num [ordinate, height]

private theorem nineBlockProfile : IsMultiplicityMeshProfile 9 (1 / 4) ordinate := by
  constructor
  · apply monotone_nat_of_le_succ
    intro n
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply Nat.cast_le.mpr
    match n with
    | 0 | 1 | 2 => decide
    | n + 3 => simp only [height]; omega
  · norm_num [ordinate, height]
  · intro j hj hjq
    by_cases h : j = 1
    · subst j
      exact ⟨2, by decide, by norm_num [ordinate, height]⟩
    · refine ⟨1, by decide, ?_⟩
      have hj₂ : 2 ≤ j := by omega
      interval_cases j <;> norm_num [ordinate, height]

private theorem nineBlockArea : prefixMeshSum 9 ordinate = 483 / 242 := by
  norm_num [prefixMeshSum, sum_range_succ, ordinate, height]

example (A : Set ℕ) (hA : (A + A)ᶜ.Finite) :
    ∀ᶠ X : ℕ in atTop, 1 / 4 ≤ (representationExcessMass A X : ℝ) / X :=
  eventually_le_excessMass_div_of_multiplicity_mesh A hA (by decide) (by norm_num)
    nineBlockProfile (nineBlockArea.trans_lt (by norm_num))

#print axioms mul_le_choose_two_add_choose_succ
#print axioms four_mul_sum_choose_differenceStarts_le_excessMass
#print axioms mul_prefixCount_sq_le_representationExcessMass
#print axioms isMultiplicityMeshProfile_excessMeshProfile
#print axioms eventually_le_excessMass_div_of_multiplicity_mesh
#print axioms eventually_le_excessMass_div_of_multiplicity_mesh_mean

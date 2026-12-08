import ErdosSwarm

/-! # Root-import checks for the transfer from representation means to prefixes -/

open AdditiveCombinatorics ErdosSwarm.Erdos28 Filter Finset
open scoped Pointwise

example (A : Set ℕ) (q m : ℕ) :
    (∑ s ∈ range (q * m), sumRep A s) ≤
      ∑ j ∈ range q, (prefixCount A ((j + 1) * m) - prefixCount A (j * m)) *
        prefixCount A ((q - j) * m) :=
  sum_sumRep_le_mesh A q m

example {b c : ℝ} (hc : 0 ≤ c) (hcb : c ^ 2 < 4 * b / Real.pi) :
    ∃ q : ℕ, 1 ≤ q ∧ ∀ A : Set ℕ,
      (∀ d : ℝ, d < b → ∀ᶠ X : ℕ in atTop, d ≤ ((∑ s ∈ range X, sumRep A s : ℕ) : ℝ) / X) →
      ∀ᶠ m : ℕ in atTop, ∃ j : ℕ, 1 ≤ j ∧ j ≤ q ∧
        c * Real.sqrt (j * m : ℕ) < ((A ∩ Set.Iio (j * m)).ncard : ℝ) :=
  exists_mesh_eventually_prefixCount_gt_of_sumRep_mean hc hcb

example (A : Set ℕ) {b c : ℝ}
    (hmean : ∀ d : ℝ, d < b →
      ∀ᶠ X : ℕ in atTop, d ≤ ((∑ s ∈ range X, sumRep A s : ℕ) : ℝ) / X)
    (hc : 0 ≤ c) (hcb : c ^ 2 < 4 * b / Real.pi) :
    ∃ᶠ n : ℕ in atTop, c * Real.sqrt n < ((A ∩ Set.Iio n).ncard : ℝ) :=
  frequently_prefixCount_gt_of_sumRep_mean A hmean hc hcb

example {M : ℕ} (hM : 1 ≤ M) {c : ℝ} (hc : 0 ≤ c)
    (hcb : c ^ 2 < (8 + 1 / (3 * (M : ℝ))) / Real.pi) :
    ∃ q : ℕ, 1 ≤ q ∧ ∀ A : Set ℕ, (A + A)ᶜ.Finite → (∀ s, sumRep A s ≤ M) →
      ∀ᶠ m : ℕ in atTop, ∃ j : ℕ, 1 ≤ j ∧ j ≤ q ∧
        c * Real.sqrt (j * m : ℕ) < ((A ∩ Set.Iio (j * m)).ncard : ℝ) :=
  exists_mesh_eventually_prefixCount_gt_of_sumRep_cap hM hc hcb

example (A : Set ℕ) (hA : (A + A)ᶜ.Finite) {M : ℕ} (hM : 1 ≤ M)
    (hcap : ∀ s, sumRep A s ≤ M) {c : ℝ} (hc : 0 ≤ c)
    (hcb : c ^ 2 < (8 + 1 / (3 * (M : ℝ))) / Real.pi) :
    ∃ᶠ n : ℕ in atTop, c * Real.sqrt n < ((A ∩ Set.Iio n).ncard : ℝ) :=
  frequently_prefixCount_gt_of_sumRep_cap A hA hM hcap hc hcb

-- Lower first mean two gives every squared coefficient below 8/π.
example (A : Set ℕ) (hmean : ∀ d : ℝ, d < 2 →
      ∀ᶠ X : ℕ in atTop, d ≤ ((∑ s ∈ range X, sumRep A s : ℕ) : ℝ) / X)
    {c : ℝ} (hc : 0 ≤ c) (hcb : c ^ 2 < 8 / Real.pi) :
    ∃ q : ℕ, 1 ≤ q ∧ ∀ᶠ m : ℕ in atTop, ∃ j : ℕ, 1 ≤ j ∧ j ≤ q ∧
      c * Real.sqrt (j * m : ℕ) < (prefixCount A (j * m) : ℝ) := by
  obtain ⟨q, hq, h⟩ := exists_mesh_eventually_prefixCount_gt_of_sumRep_mean
    (b := 2) hc (by norm_num; exact hcb)
  exact ⟨q, hq, h A hmean⟩

-- A cap of four raises the squared threshold to (8 + 1/12)/π.
example (A : Set ℕ) (hA : (A + A)ᶜ.Finite) (hcap : ∀ s, sumRep A s ≤ 4) {c : ℝ}
    (hc : 0 ≤ c) (hcb : c ^ 2 < (8 + 1 / 12) / Real.pi) :
    ∃ q : ℕ, 1 ≤ q ∧ ∀ᶠ m : ℕ in atTop, ∃ j : ℕ, 1 ≤ j ∧ j ≤ q ∧
      c * Real.sqrt (j * m : ℕ) < (prefixCount A (j * m) : ℝ) := by
  obtain ⟨q, hq, h⟩ := exists_mesh_eventually_prefixCount_gt_of_sumRep_cap
    (M := 4) (by decide) hc (by norm_num at hcb ⊢; exact hcb)
  exact ⟨q, hq, h A hA hcap⟩

-- The cap-four threshold includes 8/5, whose square already exceeds 8/π.
example (A : Set ℕ) (hA : (A + A)ᶜ.Finite) (hcap : ∀ s, sumRep A s ≤ 4) :
    8 / Real.pi < (8 / 5 : ℝ) ^ 2 ∧
      ∃ᶠ n : ℕ in atTop, (8 / 5 : ℝ) * Real.sqrt n < (prefixCount A n : ℝ) := by
  constructor
  · apply (div_lt_iff₀ Real.pi_pos).mpr
    linarith only [Real.pi_gt_d2]
  · apply frequently_prefixCount_gt_of_sumRep_cap A hA (by decide : 0 < 4) hcap (by norm_num)
    apply (lt_div_iff₀ Real.pi_pos).mpr
    norm_num
    linarith only [Real.pi_lt_d2]

#print axioms sum_sumRep_le_mesh
#print axioms sum_sumRep_le_meshCoeff_of_prefix_le
#print axioms exists_meshCoeff_lt_mul
#print axioms frequently_prefixCount_gt_of_eventually_endpoints
#print axioms exists_mesh_eventually_prefixCount_gt_of_sumRep_mean
#print axioms frequently_prefixCount_gt_of_sumRep_mean
#print axioms exists_mesh_eventually_prefixCount_gt_of_sumRep_cap
#print axioms frequently_prefixCount_gt_of_sumRep_cap

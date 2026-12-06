import ErdosSwarm

/-! Root-import checks for the factorial residue layers in Erdős problem 955. -/

namespace CheckFactorialResidueLayers

open Filter Finset ErdosSwarm.Erdos955
open _root_.Erdos955 (s)
open scoped Classical Topology

private theorem layers_eq : factorialResidueLayers =
    {n : ℕ | ∃ j : ℕ, 1 ≤ j ∧ 2 ^ (j ^ 2) ≤ n ∧ n < 2 * 2 ^ (j ^ 2) ∧ n ≡ j [MOD j.factorial]} := by
  ext n
  simp only [factorialResidueLayers, Set.mem_ofPred_eq, mem_factorialResidueLayer, factorialLayerBase]
  rfl

private theorem layer_two : factorialResidueLayer 2 = {16, 18, 20, 22, 24, 26, 28, 30} := by
  decide +kernel

private theorem second_scale {n : ℕ} (hl : 16 ≤ n) (hr : n < 512) :
    n ∈ factorialResidueLayers ↔ n ∈ factorialResidueLayer 2 :=
  mem_factorialResidueLayers_iff (by decide) hl hr

example : 16 ∈ factorialResidueLayers ∧ 17 ∉ factorialResidueLayers ∧
    30 ∈ factorialResidueLayers ∧ 31 ∉ factorialResidueLayers ∧ 32 ∉ factorialResidueLayers := by
  simp (disch := decide) only [second_scale, layer_two]
  decide +kernel

-- The right edge 16 is included when X = 8. It drops out at the strict
-- left edge when X = 32, while the next allowed point 18 stays in the window.
example : ((factorialResidueLayer 2).filter fun n => 8 < 2 * n ∧ n ≤ 2 * 8) = {16} ∧
    ((factorialResidueLayer 2).filter fun n => 32 < 2 * n ∧ n ≤ 2 * 32) =
      {18, 20, 22, 24, 26, 28, 30} := by decide +kernel

-- The third layer starts at 512, between representatives of 3 modulo 6.
example : (factorialResidueLayer 3).card = 86 := by
  have h := Nat.Ico_filter_modEq_card 512 1024 (by decide : 0 < 6) 3
  norm_num at h
  exact_mod_cast h

private noncomputable def bands : Finset (ℝ × ℝ) := {(17, 1), (20, 0)}

-- Both endpoints of the first band and the zero-radius second band count.
example : ((factorialResidueLayer 2).filter fun n : ℕ =>
    ∃ I ∈ bands, |(n : ℝ) - I.1| ≤ I.2) = {16, 18, 20} := by
  rw [layer_two]
  norm_num [bands, filter_insert, filter_singleton]

example (j K : ℕ) (C : Finset (ℝ × ℝ)) (hc : C.card ≤ K) (hw : ∀ I ∈ C, 0 ≤ I.2)
    (hsum : (∑ I ∈ C, I.2) ≤ (factorialLayerBase j : ℝ) / 8) :
    (((factorialResidueLayer j).filter fun n : ℕ => ∃ I ∈ C, |(n : ℝ) - I.1| ≤ I.2).card : ℝ) ≤
      K + (factorialLayerBase j : ℝ) / (4 * j.factorial) := calc
  _ ≤ (C.card : ℝ) + 2 * (∑ I ∈ C, I.2) / j.factorial := card_factorialResidueLayer_hit_le j C hw
  _ ≤ (K : ℝ) + 2 * ((factorialLayerBase j : ℝ) / 8) / j.factorial := by gcongr
  _ = _ := by rw [← div_div (factorialLayerBase j : ℝ) 4]; ring

example (D : ℕ) (hD : 1 ≤ D) (δ : ℝ) (hδ : 0 < δ) :
    ∃ q : ℕ, 0 < q ∧ ∀ᶠ X : ℕ in atTop, ∃ C : Finset (ResidueInterval q),
      (∑ I ∈ C, I.weight) ≤ δ * Real.log X ∧ (∀ I ∈ C, 0 ≤ I.radius) ∧
      (∑ I ∈ C, I.weight * I.radius) ≤ δ * X ∧
      ∀ n ∈ factorialResidueLayers, X < D * n → n ≤ D * X → ∃ I ∈ C, I.Matches n :=
  hasResidueIntervalCover_factorialResidueLayers D hD δ hδ

example : factorialResidueLayers.HasDensity 0 ∧ (s ⁻¹' factorialResidueLayers).HasDensity 0 ∧
    upperBuckDensity factorialResidueLayers = 1 ∧ ¬ HasSubpolynomialIntervalCover factorialResidueLayers :=
  ⟨hasDensity_zero_factorialResidueLayers, hasDensity_zero_preimage_factorialResidueLayers,
    upperBuckDensity_factorialResidueLayers, not_hasSubpolynomialIntervalCover_factorialResidueLayers⟩

example : (s ⁻¹' {n : ℕ | ∃ j : ℕ, 1 ≤ j ∧ 2 ^ (j ^ 2) ≤ n ∧ n < 2 * 2 ^ (j ^ 2) ∧
    n ≡ j [MOD j.factorial]}).HasDensity 0 :=
  layers_eq ▸ hasDensity_zero_preimage_factorialResidueLayers

example (m r N : ℕ) (hm : 0 < m) : ∃ n ≥ N, n ∈ factorialResidueLayers ∧ n ≡ r [MOD m] :=
  frequently_atTop.mp (frequently_mem_factorialResidueLayers_modEq hm r) N

example (N : ℕ) : ∃ X ≥ N, (∃ j : ℕ, 1 ≤ j ∧ X = 2 ^ (j ^ 2)) ∧
    ∀ C : Finset (ℝ × ℝ), (C.card : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) →
      (∀ I ∈ C, 0 ≤ I.2) → (∑ I ∈ C, I.2) ≤ (1 / 8 : ℝ) * X →
      ∃ n ∈ factorialResidueLayers, X < 2 * n ∧ n ≤ 2 * X ∧
        ∀ I ∈ C, I.2 < |(n : ℝ) - I.1| := by
  obtain ⟨X, hN, j, hj, hX, hmiss⟩ := frequently_atTop.mp
    frequently_factorialResidueLayers_misses_subpolynomialCover N
  exact ⟨X, hN, ⟨j, hj, hX⟩, hmiss⟩

#print axioms hasResidueIntervalCover_factorialResidueLayers
#print axioms hasDensity_zero_factorialResidueLayers
#print axioms hasDensity_zero_preimage_factorialResidueLayers
#print axioms upperBuckDensity_factorialResidueLayers
#print axioms tendsto_factorial_div_sqrt_factorialLayerBase
#print axioms card_factorialResidueLayer_hit_le
#print axioms frequently_factorialResidueLayers_misses_subpolynomialCover
#print axioms not_hasSubpolynomialIntervalCover_factorialResidueLayers

end CheckFactorialResidueLayers

import ErdosSwarm

/-! Root-import checks for the gain from repeated binary label sums in Erdős #530. -/

namespace CheckEnergyProjection

open Finset Filter ErdosSwarm.Erdos530BinaryEnergyProjection
  ErdosSwarm.Erdos530BinaryRestriction ErdosSwarm.Erdos530SymbolSpace
open scoped Topology

-- A target larger than the initial singleton, including equality at the scale cutoff.
example : ∃ L : (Fin 0 → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2),
    (4 : ℝ) * (1 - Real.exp (-((1 + (3 / 4) ^ 2 / 64) / 4))) ≤
      (({0} : Finset (Fin 0 → ZMod 2)).image L).card := by
  let X : Finset (Fin 0 → ZMod 2) := {0}
  have hE : X.addEnergy X = 1 := by decide
  simpa [X, ZMod.card, Fintype.card_fin] using
    exists_projection_of_energy (W := Fin 2 → ZMod 2) X (singleton_nonempty _) (η := 3 / 4)
      (by norm_num) (by rw [hE]; norm_num [X]) (by norm_num [X, ZMod.card])

example : normalizedEnergy (∅ : Finset (ZMod 2)) = 0 := by simp [normalizedEnergy]

private theorem new_occupancy_lower : (163 : ℝ) < 256 * (1 - Real.exp (-(65 / 64))) := by
  have hp : (256 / 93 : ℝ) < Real.exp (65 / 64) :=
    lt_of_lt_of_le (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 65 / 64) 7)
  rw [Real.exp_neg]
  have hsmall : (Real.exp (65 / 64))⁻¹ < 93 / 256 := by
    apply (inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)).mpr
    linarith only [hp]
  linarith only [hsmall]

-- Both rounded guarantees are certified separately from the Python checker.
example : ⌈256 * (1 - Real.exp (-1))⌉₊ = 162 ∧
    ⌈256 * (1 - Real.exp (-(65 / 64)))⌉₊ = 164 := by
  constructor
  · apply (Nat.ceil_eq_iff (by decide)).mpr
    norm_num
    constructor <;> linarith only [Real.exp_neg_one_gt_d9, Real.exp_neg_one_lt_d9]
  · apply (Nat.ceil_eq_iff (by decide)).mpr
    constructor
    · exact_mod_cast new_occupancy_lower
    · have hstep : 63 / 64 ≤ Real.exp (-(1 / 64)) := by
        linarith only [Real.add_one_le_exp (-(1 / 64))]
      rw [show -(65 / 64 : ℝ) = -1 + -(1 / 64) by norm_num, Real.exp_add]
      norm_num1
      linarith only [mul_le_mul_of_nonneg_left hstep (Real.exp_pos (-1)).le,
        Real.exp_neg_one_gt_d9]

-- The larger integer guarantee transfers to the actual linear projection.
example {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
    (X : Finset V) (hx : X.card = 256) (he : X.addEnergy X = 256 ^ 3) :
    ∃ L : V →ₗ[ZMod 2] (Fin 8 → ZMod 2), 164 ≤ (X.image L).card := by
  have hne := card_pos.mp (show 0 < X.card by omega)
  obtain ⟨L, hL⟩ := exists_projection_of_energy (W := Fin 8 → ZMod 2) X hne (η := 1)
    (by norm_num) (by norm_num [he, hx]) (by norm_num [hx, ZMod.card])
  norm_num [hx, ZMod.card] at hL
  refine ⟨L, ?_⟩
  exact_mod_cast new_occupancy_lower.trans_le hL

private def sectionPoints : Finset ℕ := {0, 1, 3, 4}
private def label (b : sectionPoints) : ZMod 2 × ZMod 2 := ((b.val % 3 : ℕ), (b.val / 3 : ℕ))

private theorem preserves : PreservesSums sectionPoints label := by unfold PreservesSums; decide

-- The two digits fill the four binary cells. Adding the missing midpoint 2
-- makes every sum-preserving binary labelling of [0,4] factor through parity.
example : sectionPoints ⊆ range 5 ∧ classCount (ZMod 2) (range 5) = 2 ∧
    classCount (ZMod 2) sectionPoints = 4 ∧ normalizedEnergy (univ.image label) = 1 := by
  have hamb := classCount_scaffolding (C := range 5) (H := 2) (by decide)
    (fun j hj => mem_range.mpr (by omega)) (fun i hi => mem_range.mpr (by omega))
    (fun n hn => by have := mem_range.mp hn; omega) 2
  have hi : Function.Injective label := by decide
  have hX : univ.image label = univ := by decide
  refine ⟨by decide, hamb.trans (by decide), ?_, ?_⟩
  · exact (classCount_eq_card_of_injective (ZMod 2) _ label preserves hi).trans (by decide)
  · rw [hX, normalizedEnergy, Finset.addEnergy_univ_left]
    norm_num [ZMod.card]

example : ∃ S ⊆ sectionPoints, IsSidon (S : Set ℕ) ∧
    coefficient * Real.sqrt (65 / 16) ≤ S.card := by
  have hX : univ.image label = univ := by decide
  have hsid := exists_sidon_subset_of_label_energy
    (fun a b (h : a + a = b + b) => by omega) _ label preserves
  rw [hX] at hsid
  norm_num [normalizedEnergy, Finset.addEnergy_univ_left, ZMod.card] at hsid ⊢
  exact hsid

-- Recompute the symbols on B and restrict them to C. A lower bound on
-- the intrinsic sextuple count of C supplies the energy hypothesis.
open scoped Classical in
example {A B C : Finset ℝ} (hCB : C ⊆ B) (hBA : B ⊆ A) (hne : C.Nonempty)
    (hi : Function.Injective (fun c : C => symbol (ZMod 2) B ⟨c.1, hCB c.2⟩))
    {η : ℝ} (hη : 0 < η)
    (hT : η * (C.card : ℝ) ^ 3 ≤ (ErdosSwarm.Erdos530WeightedPairs.sextuples C).card) :
    ∃ S ⊆ C, S ⊆ A ∧ IsSidon (S : Set ℝ) ∧
      coefficient * Real.sqrt ((1 + η ^ 2 / 64) * C.card) ≤ S.card := by
  have : Finite (SymbolSpace (ZMod 2) B) := Module.finite_of_finite (ZMod 2)
  let : Fintype (SymbolSpace (ZMod 2) B) := Fintype.ofFinite _
  let f (c : C) := symbol (ZMod 2) B ⟨c.1, hCB c.2⟩
  have hf : PreservesSums C f := fun a b c d e => symbol_preservesSums (ZMod 2) B _ _ _ _ e
  have hE := ErdosSwarm.Erdos530WeightedPairs.card_sextuples_le_labelEnergy f hf
  rw [labelEnergy_eq_addEnergy C f hi] at hE
  obtain ⟨S, hSC, hs, hsize⟩ := exists_sidon_subset_of_energy_lower_bound C hne f hf hi hη.le
    (hT.trans (Nat.cast_le.mpr hE))
  exact ⟨S, hSC, hSC.trans (hCB.trans hBA), hs, hsize⟩

-- The sequence statement uses the symbols of each restriction B n, with a
-- separate symbol space at each n. Its conclusion also applies to maximizing B n.
open scoped Classical in
example (A B : ℕ → Finset ℝ) (hBA : ∀ n, B n ⊆ A n)
    (hs : Tendsto (fun n => ((A n).maxSidonSubsetCard : ℝ) / Real.sqrt (A n).card)
      atTop (𝓝 (2 / (3 * Real.sqrt 3))))
    (hd : Tendsto (fun n => (classCount (ZMod 2) (B n) : ℝ) / (A n).card)
      atTop (𝓝 (4 / (27 * coefficient ^ 2)))) :
    Tendsto (fun n => normalizedEnergy (univ.image (symbol (ZMod 2) (B n)))) atTop (𝓝 0) := by
  classical
  have (n : ℕ) : Finite (SymbolSpace (ZMod 2) (B n)) := Module.finite_of_finite (ZMod 2)
  let (n : ℕ) : Fintype (SymbolSpace (ZMod 2) (B n)) := Fintype.ofFinite _
  exact tendsto_normalizedEnergy_of_density_cap A B hBA (fun n => symbol (ZMod 2) (B n))
    (fun n => symbol_preservesSums _ _) hs hd

#print axioms energy_le_image_add_loss
#print axioms exists_low_overlap_direction
#print axioms card_image_quotient_line
#print axioms exists_projection_of_energy
#print axioms exists_sidon_subset_of_energy_lower_bound
#print axioms exists_sidon_subset_of_binary_class_energy
#print axioms exists_sidon_subset_of_sextuple_count
#print axioms limsup_energyWeightedCard_div_card_le
#print axioms tendsto_normalizedEnergy_of_density_cap

end CheckEnergyProjection

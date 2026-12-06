import ErdosSwarm

/-! Root-import checks for forward images of density-zero sets under an aliquot bijection. -/

namespace CheckBijectiveImages

open ErdosSwarm.Erdos955 Finset
open _root_.Erdos955 (s)
open scoped Classical

example {P : Set ℕ} (hP : Set.BijOn s P P) :
    P.HasDensity 0 ↔ ∀ A ⊆ P, A.HasDensity 0 → (s '' A).HasDensity 0 :=
  hasDensity_zero_iff_image_of_aliquot_bijOn hP

example : (Function.periodicPts s).HasDensity 0 ↔
    ∀ A ⊆ Function.periodicPts s, A.HasDensity 0 → (s '' A).HasDensity 0 :=
  hasDensity_zero_periodicPts_iff_image

private noncomputable def endpoints (P : Set ℕ) (k X : ℕ) (η : ℝ) : Finset ℕ :=
  (range X).filter (· ∈ (P ∩ {x | 1 + 3 * η < aliquotRatio x}) \
    ((s^[k]) '' (P ∩ aliquotRatioDeviationSet k η)))

example {P : Set ℕ} (hsurj : Set.SurjOn s P P) (k X : ℕ) {η : ℝ} (hη : 0 < η) :
    (endpoints P k X η).card ≤ ⌈(X : ℝ) / (1 + η) ^ k⌉₊ :=
  card_aliquot_expanding_endpoints_le hsurj k X hη

private theorem endpoints_zero_steps (P : Set ℕ) (X : ℕ) {η : ℝ} (hη : 0 < η) :
    endpoints P 0 X η = (range X).filter (· ∈ P ∩ {x | 1 + 3 * η < aliquotRatio x}) := by
  have hd : aliquotRatioDeviationSet 0 η = ∅ := by
    ext n
    simp [aliquotRatioDeviationSet, hη.not_ge]
  simp [endpoints, hd]

example (P : Set ℕ) (k X : ℕ) {η : ℝ} (hη : 0 < η) :
    endpoints P k 0 η = ∅ ∧ ⌈(0 : ℝ) / (1 + η) ^ k⌉₊ = 0 ∧
    endpoints P 0 X η = (range X).filter (· ∈ P ∩ {x | 1 + 3 * η < aliquotRatio x}) ∧
      ⌈(X : ℝ) / (1 + η) ^ 0⌉₊ = X := by
  exact ⟨by simp [endpoints], by simp, endpoints_zero_steps P X hη, by simp⟩

private def pair : Set ℕ := {220, 284}

private theorem s220 : s 220 = 284 := by decide +kernel
private theorem s284 : s 284 = 220 := by decide +kernel

private theorem bijOn_pair : Set.BijOn s pair pair := by
  refine ⟨?_, Set.injOn_pair.mpr (by norm_num [s220, s284]), ?_⟩
  · rintro n (rfl | rfl : n = 220 ∨ n = 284) <;> simp [pair, s220, s284]
  · rintro n (rfl | rfl : n = 220 ∨ n = 284)
    · exact ⟨284, Or.inr rfl, s284⟩
    · exact ⟨220, Or.inl rfl, s220⟩

example : (s '' ({284} : Set ℕ)) = {220} ∧ (s '' ({284} : Set ℕ)).HasDensity 0 := by
  refine ⟨by simp [s284], (hasDensity_zero_iff_image_of_aliquot_bijOn bijOn_pair).mp
    (Nat.hasDensity_zero_of_finite ((Set.finite_singleton 284).insert 220)) _ ?_
    (Nat.hasDensity_zero_of_finite (Set.finite_singleton 284))⟩
  exact Set.singleton_subset_iff.mpr (Or.inr rfl)

-- At η = 16/165 the endpoint 220 lies exactly on the excluded ratio threshold.
-- A smaller η admits it at depth zero. At depth one its predecessor 284 deviates.
example : aliquotRatio 220 = 71 / 55 ∧ aliquotRatio 220 = 1 + 3 * (16 / 165) ∧
    220 ∉ endpoints pair 0 221 (16 / 165) ∧ 220 ∉ endpoints pair 0 220 (1 / 11) ∧
    220 ∈ endpoints pair 0 221 (1 / 11) ∧ 220 ∉ endpoints pair 1 221 (1 / 11) := by
  rw [endpoints_zero_steps pair 221 (by norm_num : (0 : ℝ) < 16 / 165),
    endpoints_zero_steps pair 220 (by norm_num : (0 : ℝ) < 1 / 11),
    endpoints_zero_steps pair 221 (by norm_num : (0 : ℝ) < 1 / 11)]
  refine ⟨by norm_num [aliquotRatio, s220], by norm_num [aliquotRatio, s220], ?_, ?_, ?_, ?_⟩
  · intro h
    have hr := (mem_filter.mp h).2.2
    norm_num [aliquotRatio, s220] at hr
  · exact fun h => (Nat.lt_irrefl 220) (mem_range.mp (mem_filter.mp h).1)
  · exact mem_filter.mpr ⟨mem_range.mpr (by decide), Or.inl rfl, by norm_num [aliquotRatio, s220]⟩
  · intro h
    apply (mem_filter.mp h).2.2
    refine ⟨284, ⟨Or.inr rfl, 1, le_rfl, ?_⟩, ?_⟩
    · norm_num [Function.iterate_one, aliquotRatio, s220, s284]
    · simpa using s284

#print axioms card_aliquot_expanding_endpoints_le
#print axioms hasDensity_zero_iff_image_of_aliquot_bijOn
#print axioms hasDensity_zero_periodicPts_iff_image

end CheckBijectiveImages

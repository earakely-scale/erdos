import ErdosSwarm

/-! # Root-import checks for the finite gain and the asymptotic binary class density cap -/

namespace CheckBinaryDensity

open Finset Filter ErdosSwarm.Erdos530BinaryRestriction ErdosSwarm.Erdos530SymbolSpace
open scoped Topology

example (A : Finset ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ B ∈ A.powerset, (4 / (27 * coefficient ^ 2) + ε) * A.card ≤ (classCount (ZMod 2) B : ℝ) →
      ∃ S ⊆ B, IsSidon (S : Set ℝ) ∧
        Real.sqrt (4 / 27 + coefficient ^ 2 * ε) * Real.sqrt A.card ≤ S.card :=
  fun B _ h => exists_sidon_subset_of_binary_density B hε h

-- Both maxima are actual maxima over the powerset, including when its only member is ∅.
example : maxBinaryClassCount (∅ : Finset ℝ) = 0 ∧ (∅ : Finset ℝ).maxSidonSubsetCard = 0 := by
  simp [maxBinaryClassCount, maxSidonSubsetCard, IsSidon]

example (ε : ℝ) (hε : 0 < ε) :
    ∃ S ⊆ (∅ : Finset ℝ), IsSidon (S : Set ℝ) ∧
      Real.sqrt (4 / 27 + coefficient ^ 2 * ε) * Real.sqrt (∅ : Finset ℝ).card ≤ S.card :=
  exists_sidon_subset_of_binary_density ∅ hε (by simp)

private noncomputable def ambient : Finset ℝ := {0, 1, 2, 3}
private noncomputable def restricted : Finset ℝ := {0, 1, 3}

private theorem restricted_subset : restricted ⊆ ambient := by
  simp [restricted, ambient, insert_subset_iff]

private theorem ambient_card : ambient.card = 4 := by
  norm_num [ambient, card_insert_of_notMem]

-- All pair sums in {0,1,3} determine their unordered pair, so distinct basis labels work.
private theorem restricted_classes : classCount (ZMod 2) restricted = 3 := by
  classical
  have hs : IsSidon (restricted : Set ℝ) := by
    norm_num [IsSidon, restricted, forall_mem_insert]
  let f (x : restricted) := Finsupp.single x (1 : ZMod 2)
  have hf : PreservesSums restricted f := by
    intro a b c d h
    rcases hs a a.2 c c.2 b b.2 d d.2 h with h | h
    · rw [show a = c from Subtype.ext h.1, show b = d from Subtype.ext h.2]
    · rw [show a = d from Subtype.ext h.1, show b = c from Subtype.ext h.2, add_comm]
  rw [classCount_eq_card_of_injective (ZMod 2) restricted f hf
    (Finsupp.single_left_injective one_ne_zero)]
  norm_num [restricted, card_insert_of_notMem]

-- Restoring 2 forces the endpoint labels of both three-term progressions to agree.
private theorem ambient_classes_le_two : classCount (ZMod 2) ambient ≤ 2 := by
  classical
  let f := symbol (ZMod 2) ambient
  let x₀ : ambient := ⟨0, by simp [ambient]⟩
  let x₁ : ambient := ⟨1, by simp [ambient]⟩
  let x₂ : ambient := ⟨2, by simp [ambient]⟩
  let x₃ : ambient := ⟨3, by simp [ambient]⟩
  have ends (a b m : ambient) (he : (a : ℝ) + b = (m : ℝ) + m) : f a = f b := by
    apply sub_eq_zero.mp
    simpa only [f, ZModModule.sub_eq_add, ZModModule.add_self] using
      symbol_preservesSums (ZMod 2) ambient a b m m he
  have h02 := ends x₀ x₂ x₁ (by norm_num [x₀, x₁, x₂])
  have h13 := ends x₁ x₃ x₂ (by norm_num [x₁, x₂, x₃])
  have hcover : univ.image f ⊆ {f x₀, f x₁} := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := mem_image.mp hy
    rcases (show x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 by
      simpa only [ambient, mem_insert, mem_singleton] using x.property) with h | h | h | h
    · simp [show x = x₀ from Subtype.ext h]
    · simp [show x = x₁ from Subtype.ext h]
    · simp [show x = x₂ from Subtype.ext h, ← h02]
    · simp [show x = x₃ from Subtype.ext h, ← h13]
  exact (card_le_card hcover).trans card_le_two

-- The maximum is 3. Counting the labels on the ambient set would give at most 2.
example : maxBinaryClassCount ambient = 3 ∧ classCount (ZMod 2) ambient < 3 := by
  refine ⟨le_antisymm (Finset.sup_le fun C hC => ?_) ?_, ambient_classes_le_two.trans_lt (by decide)⟩
  · rcases (mem_powerset.mp hC).eq_or_lt with rfl | hproper
    · exact ambient_classes_le_two.trans (by decide)
    · have hsize := card_lt_card hproper
      rw [ambient_card] at hsize
      exact (classCount_le_card _ _).trans (Nat.le_of_lt_succ hsize)
  · rw [← restricted_classes]
    exact le_sup (mem_powerset.mpr restricted_subset)

-- At ε = 3/10 the finite gain gives at least two points in the chosen restriction.
example : ∃ S ⊆ restricted, IsSidon (S : Set ℝ) ∧ 2 ≤ S.card := by
  have hdensity : (4 / (27 * coefficient ^ 2) + 3 / 10) * ambient.card ≤
      (classCount (ZMod 2) restricted : ℝ) := by
    rw [restricted_classes, ambient_card]
    push_cast
    linarith only [binary_density_cap_bounds.2]
  obtain ⟨S, hS, hs, hcard⟩ := exists_sidon_subset_of_binary_density restricted (by norm_num) hdensity
  have hgain : 1 / 2 < Real.sqrt (4 / 27 + coefficient ^ 2 * (3 / 10)) := by
    apply Real.lt_sqrt_of_sq_lt
    linarith only [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.58454451428)
      coefficient_bounds.1.le 2]
  rw [ambient_card] at hcard
  norm_num at hcard
  have hs_gt : (1 : ℝ) < S.card := by linarith only [hgain, hcard]
  exact ⟨S, hS, hs, by exact_mod_cast hs_gt⟩

example (A : ℕ → Finset ℝ) (hN : Tendsto (fun n => (A n).card) atTop atTop)
    (hs : Tendsto (fun n => ((A n).maxSidonSubsetCard : ℝ) / Real.sqrt (A n).card)
      atTop (𝓝 (2 / (3 * Real.sqrt 3)))) :
    limsup (fun n => (((A n).powerset.sup (classCount (ZMod 2)) : ℕ) : ℝ) / (A n).card)
      atTop ≤ 4 / (27 * coefficient ^ 2) :=
  limsup_maxBinaryClassCount_div_card_le A hN hs

example : 0.4335718212 < 4 / (27 * coefficient ^ 2) ∧
    4 / (27 * coefficient ^ 2) < 0.4335718214 := binary_density_cap_bounds

#print axioms ErdosSwarm.Erdos530BinaryRestriction.exists_sidon_subset_of_binary_density
#print axioms ErdosSwarm.Erdos530BinaryRestriction.baseline_lt_binary_gain
#print axioms ErdosSwarm.Erdos530BinaryRestriction.coefficient_sq_mul_maxBinaryClassCount_le
#print axioms ErdosSwarm.Erdos530BinaryRestriction.limsup_maxBinaryClassCount_div_card_le
#print axioms ErdosSwarm.Erdos530BinaryRestriction.binary_density_cap_bounds

end CheckBinaryDensity

import ErdosSwarm

/-! # Root-import checks for the dyadic and optimized binary restriction bounds -/

namespace CheckBinaryRestriction

open Finset ErdosSwarm.Erdos530SymbolSpace ErdosSwarm.Erdos530BinaryRestriction
open ErdosSwarm.Erdos530BinaryCubic.Example
open scoped ErdosSwarm.Erdos530BinaryCubic.Example

private theorem double_injective : Function.Injective fun n : ℕ => n + n :=
  fun a b he => by change a + a = b + b at he; omega

-- Both bounds use the symbols computed on the chosen restriction.
example (B : Finset ℝ) (h a : ℕ) (hh : h ≤ classCount (ZMod 2) B) :
    ∃ S ⊆ B, IsSidon (S : Set ℝ) ∧
      (2 : ℝ) ^ a * (1 - Real.exp (-(h : ℝ) / ((2 : ℝ) ^ a) ^ 2)) ≤ S.card :=
  exists_sidon_subset_dyadic (fun _ _ he => by linarith) B h hh a

example {A B : Finset ℝ} (hBA : B ⊆ A) :
    ∃ S ⊆ A, IsSidon (S : Set ℝ) ∧
      (1 - cubicRoot) / Real.sqrt (-Real.log cubicRoot) *
        Real.sqrt (classCount (ZMod 2) B) ≤ S.card :=
  exists_sidon_subset_real_of_binary_classes hBA

example (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    x + x ^ 2 + x ^ 3 = 1 ↔ x = cubicRoot :=
  ⟨eq_cubicRoot hx, fun he => he ▸ cubicRoot_equation⟩

example : cubicRoot ∈ Set.Ioo (0 : ℝ) 1 ∧
    2 * (1 - cubicRoot) = 1 - cubicRoot ^ 4 := by
  exact ⟨⟨by linarith [cubicRoot_mem.1], by linarith [cubicRoot_mem.2]⟩, cubicRoot_endpoint⟩

example (B : Finset ℕ) (a : ℕ) :
    ∃ S ⊆ B, IsSidon (S : Set ℕ) ∧
      (2 : ℝ) ^ a * (1 - Real.exp (-(0 : ℝ) / ((2 : ℝ) ^ a) ^ 2)) ≤ S.card := by
  simpa only [Nat.cast_zero] using exists_sidon_subset_dyadic double_injective B 0 (Nat.zero_le _) a

-- Empty input is allowed at every scale, including a = 0.
example (a : ℕ) : ∃ S ⊆ (∅ : Finset ℕ), IsSidon (S : Set ℕ) ∧ S.card = 0 := by
  obtain ⟨S, hS, hs, _⟩ := exists_sidon_subset_dyadic double_injective ∅ 0 (by simp) a
  exact ⟨S, hS, hs, Nat.eq_zero_of_le_zero (by simpa using card_le_card hS)⟩

-- The optimized bound at zero classes is attained by the empty restriction itself.
example : ∃ S ⊆ (∅ : Finset ℕ), IsSidon (S : Set ℕ) ∧
    coefficient * Real.sqrt (classCount (ZMod 2) (∅ : Finset ℕ)) = S.card := by
  obtain ⟨S, hS, hs, _⟩ := exists_sidon_subset_of_binary_classes double_injective (∅ : Finset ℕ)
  have hcard : S.card = 0 := Nat.eq_zero_of_le_zero (by simpa using card_le_card hS)
  exact ⟨S, hS, hs, by simp [hcard]⟩

-- The accepted 17-point example maps onto all sixteen cells of the binary plane.
private theorem sixteen_classes : 16 ≤ classCount (ZMod 2) source := by
  have he : (univ.image fun b : source => label b.val) = source.image label := by
    ext z
    simp [mem_image]
  have hc := card_image_le_classCount (ZMod 2) source _ label_preservesSums
  rw [he, occupied_cells.2.2.1] at hc
  exact hc

-- At q = 1 a positive number of symbols guarantees a nonempty Sidon set.
example : ∃ S ⊆ source, IsSidon (S : Set ℕ) ∧ 1 ≤ S.card := by
  obtain ⟨S, hS, hs, hc⟩ :=
    exists_sidon_subset_dyadic double_injective source 16 sixteen_classes 0
  have hp : Real.exp (-16) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  norm_num at hc
  exact ⟨S, hS, hs, by exact_mod_cast (show (0 : ℝ) < S.card by linarith)⟩

-- At q = 4 the bound is 4(1−e⁻¹) > 2, so it gives three strict Sidon representatives.
example : ∃ S ⊆ source, IsSidon (S : Set ℕ) ∧ 3 ≤ S.card := by
  obtain ⟨S, hS, hs, hc⟩ :=
    exists_sidon_subset_dyadic double_injective source 16 sixteen_classes 2
  norm_num at hc
  have ht : (2 : ℝ) < S.card := by linarith [Real.exp_neg_one_lt_half]
  exact ⟨S, hS, hs, by exact_mod_cast ht⟩

-- The exported rational bounds imply the enclosure in Theorem 3.
example : 0.5845445142 < coefficient ∧ coefficient < 0.5845445144 := by
  constructor <;> linarith [coefficient_bounds.1, coefficient_bounds.2]

-- The optimized inequality independently gives at least three points on the same source.
example : ∃ S ⊆ source, IsSidon (S : Set ℕ) ∧ 3 ≤ S.card := by
  obtain ⟨S, hS, hs, hc⟩ := exists_sidon_subset_of_binary_classes double_injective source
  have hfour : 4 ≤ Real.sqrt (classCount (ZMod 2) source) := calc
    (4 : ℝ) = Real.sqrt 16 := by norm_num
    _ ≤ _ := Real.sqrt_le_sqrt (by exact_mod_cast sixteen_classes)
  have hpos : 0 ≤ coefficient := by linarith [coefficient_bounds.1]
  have ht : (2 : ℝ) < S.card := calc
    _ < 0.58454451428 * 4 := by norm_num
    _ ≤ _ := mul_le_mul coefficient_bounds.1.le hfour (by norm_num) hpos
    _ ≤ _ := hc
  exact ⟨S, hS, hs, by exact_mod_cast ht⟩

#print axioms ErdosSwarm.Erdos530BinaryRestriction.exists_sidon_subset_dyadic
#print axioms ErdosSwarm.Erdos530BinaryRestriction.eq_cubicRoot
#print axioms ErdosSwarm.Erdos530BinaryRestriction.cubicRoot_endpoint
#print axioms ErdosSwarm.Erdos530BinaryRestriction.exists_dyadic_scale
#print axioms ErdosSwarm.Erdos530BinaryRestriction.exists_sidon_subset_of_binary_classes
#print axioms ErdosSwarm.Erdos530BinaryRestriction.exists_sidon_subset_real_of_binary_classes

end CheckBinaryRestriction

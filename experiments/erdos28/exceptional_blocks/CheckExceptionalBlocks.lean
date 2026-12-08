import ErdosSwarm

/-! # Arbitrary cutoffs and endpoints in the four-adic block count for Erdős problem 28 -/

open AdditiveCombinatorics ErdosSwarm.Erdos28 Finset Real
open scoped Pointwise

local notation "M(" A "," X ")" => (∑ s ∈ range X, sumRep A s : ℕ)

open scoped Classical in
example (A : Set ℕ) (hA : (A + A)ᶜ.Finite) (K m : ℕ)
    (h : max 4 (max K (A + A)ᶜ.ncard) ≤ 2 ^ m) :
    ((range (m + 1)).filter (fun j => ∃ X : ℕ,
      2 * 4 ^ (m + j) + 1 ≤ X ∧ X < 2 * 4 ^ (m + j + 1) + 1 ∧
      (M(A,X) : ℝ) ≤ 2 * X + K * √(X : ℝ))).card ≤ 112 * (3 * K + 7) ^ 2 := by
  obtain ⟨hm, hK, hH⟩ := (max_le_iff.mp h).imp_right max_le_iff.mp
  simpa only [fourAdicCutoff, mem_Ico, and_assoc] using
    card_low_firstMoment_blocks_le A hA K m hm hK hH

open scoped Classical in
example (A : Set ℕ) (hA : (A + A)ᶜ.Finite) (K m : ℕ)
    (hm : 4 ≤ 2 ^ m) (hK : K ≤ 2 ^ m) (hH : (A + A)ᶜ.ncard ≤ 2 ^ m) :
    ((range (m + 1)).filter (fun j => let X := 2 * 4 ^ (m + j) + 1
      (M(A,X) : ℝ) ≤ 2 * X + K * √(X : ℝ))).card ≤ 112 * (3 * K + 7) ^ 2 :=
  card_low_firstMoment_endpoints_le A hA K m hm hK hH

open scoped Classical in
example (A : Set ℕ) (hA : (A + A)ᶜ.Finite) (m : ℕ)
    (hm : 4 ≤ 2 ^ m) (hH : (A + A)ᶜ.ncard ≤ 2 ^ m) :
    ((range (m + 1)).filter (fun j => ∃ X ∈ Ico (fourAdicCutoff (m + j))
      (fourAdicCutoff (m + j + 1)), (M(A,X) : ℝ) ≤ 2 * X)).card ≤ 5488 := by
  have bound := card_low_firstMoment_blocks_le A hA 0 m hm (Nat.zero_le _) hH
  norm_num only [Nat.cast_zero, zero_mul, add_zero] at bound
  apply le_trans _ bound
  apply card_le_card
  intro j hj
  simpa only [mem_filter] using hj

example : 33 ∈ Ico (fourAdicCutoff 2) (fourAdicCutoff 3) ∧
    34 ∈ Ico (fourAdicCutoff 2) (fourAdicCutoff 3) ∧
    128 ∈ Ico (fourAdicCutoff 2) (fourAdicCutoff 3) ∧
    129 ∉ Ico (fourAdicCutoff 2) (fourAdicCutoff 3) ∧
    129 ∈ Ico (fourAdicCutoff 3) (fourAdicCutoff 4) := by decide

-- The first moment can cross the threshold inside a block, even one step from its start.
private def sample (n : ℕ) : Prop :=
  n ∈ ({0, 2, 3, 4, 5, 7, 16, 18, 24, 27, 30, 32} : Finset ℕ) ∨ 34 ≤ n

private instance : DecidablePred sample := fun n => by unfold sample; infer_instance

private def sampleCount (s : ℕ) : ℕ :=
  ((antidiagonal s).filter fun p => sample p.1 ∧ sample p.2).card

private def sampleBasis : Set ℕ := sample

private theorem sampleCount_eq (s : ℕ) : sumRep sampleBasis s = sampleCount s := by
  rw [sumRep_def]
  congr

-- All integers from 34 on are represented as 0+n. Check the smaller sums exactly.
example : (sampleBasis + sampleBasis)ᶜ = (↑({1, 13, 15, 17} : Finset ℕ) : Set ℕ) := by
  ext n
  change n ∉ sampleBasis + sampleBasis ↔ n ∈ ({1, 13, 15, 17} : Finset ℕ)
  by_cases hn : n < 34
  · have h : ∀ s ∈ range 34, sampleCount s = 0 ↔ s ∈ ({1, 13, 15, 17} : Finset ℕ) := by
      decide +kernel
    rw [← sumRep_eq_zero_iff_not_mem_add, sampleCount_eq]
    exact h n (mem_range.mpr hn)
  · have hnA : n ∈ sampleBasis := Or.inr (by omega)
    have h0 : 0 ∈ sampleBasis := by change sample 0; decide
    have hsum : n ∈ sampleBasis + sampleBasis := by simpa using Set.add_mem_add h0 hnA
    simp only [hsum, not_true_eq_false, mem_insert, mem_singleton, false_iff]
    omega

example : ¬ (M(sampleBasis,33) : ℝ) ≤ 2 * 33 + 4 * √33 ∧
    (M(sampleBasis,34) : ℝ) ≤ 2 * 34 + 4 * √34 := by
  have h : M(sampleBasis,33) = 89 ∧ M(sampleBasis,34) = 91 := by
    simp only [sampleCount_eq]
    decide +kernel
  rw [h.1, h.2]
  constructor
  · have hroot : √(33 : ℝ) < 23 / 4 := (sqrt_lt' (by norm_num)).mpr (by norm_num)
    norm_num only [Nat.cast_ofNat]
    linarith
  · have hroot : (23 / 4 : ℝ) ≤ √34 := le_sqrt_of_sq_le (by norm_num)
    norm_num only [Nat.cast_ofNat]
    linarith

#print axioms card_low_firstMoment_blocks_le
#print axioms card_low_firstMoment_endpoints_le

import ErdosSwarm

/-! # Short-difference bounds at zero length, at a repeated gap and at a forced later endpoint -/

open Finset
open ErdosSwarm.Erdos39
open ErdosSwarm.Erdos530Gap (differenceStarts)

example (S : Finset ℕ) (L q : ℕ) :
    ∑ i ∈ range q, (S ∩ Ioc (i * L) ((i + 1) * L)).card ^ 2 ≤
      (S ∩ Icc 1 (q * L)).card + 2 * ∑ d ∈ Ico 1 L, (differenceStarts S d).card :=
  sum_sq_block_counts_le_differenceStarts S L q

example (S : Finset ℕ) (g m : ℕ)
    (h : ∀ d, 1 ≤ d → d < 4 ^ m → (differenceStarts S d).card ≤ g) :
    ∃ j ≤ m, (m + 1) * (S ∩ Icc 1 (4 ^ (m + j))).card ^ 2 ≤
      4 * (3 * g + 1) * 4 ^ (m + j) :=
  exists_sparse_pow_four_prefix_of_bounded_differences S g m h

example (S : Finset ℕ) (m : ℕ) :
    ∃ j ≤ m, (m + 1) * (S ∩ Icc 1 (4 ^ (m + j))).card ^ 2 ≤
      4 * (4 ^ m + 3 * ∑ d ∈ Ico 1 (4 ^ m), (differenceStarts S d).card) * 4 ^ j :=
  exists_sparse_pow_four_prefix_of_difference_sum S m

-- With zero block length, the positive-gap range and every block are empty.
example (S : Finset ℕ) (q : ℕ) :
    ∑ _i ∈ range q, (S ∩ Ioc 0 0).card ^ 2 ≤ 0 := calc
  _ ≤ (S ∩ Icc 1 (q * 0)).card + 2 * ∑ d ∈ Ico 1 0, (differenceStarts S d).card :=
    sum_sq_block_counts_le_differenceStarts S 0 q
  _ = 0 := by simp

-- At depth zero the gap hypothesis is vacuous, even with multiplicity bound zero.
example (S : Finset ℕ) : (S ∩ Icc 1 1).card ^ 2 ≤ 4 := by
  obtain ⟨j, hj, h⟩ := exists_sparse_pow_four_prefix_of_bounded_differences S 0 0
    (fun d hd hlt => by simp only [pow_zero] at hlt; omega)
  obtain rfl := Nat.eq_zero_of_le_zero hj
  simpa using h

-- The endpoint d = 4 is excluded at m = 1. It has several starts, while every
-- smaller positive gap has multiplicity zero. The set also contains zero.
private def spaced : Finset ℕ := {0, 4, 8, 12, 16, 20}

example : (differenceStarts spaced 4).card = 5 := by decide

example : ∃ j ≤ 1, 2 * (spaced ∩ Icc 1 (4 ^ (1 + j))).card ^ 2 ≤ 4 * 4 ^ (1 + j) := by
  apply exists_sparse_pow_four_prefix_of_bounded_differences spaced 0 1
  intro d hd hlt
  norm_num at hlt
  interval_cases d <;> decide

-- The two starts of gap one lie in different length-two blocks. Counting
-- the gap just once would give six on the right when the left side is eight.
private def repeated : Finset ℕ := {1, 2, 5, 6}

example : differenceStarts repeated 1 = {1, 5} ∧
    (∑ i ∈ range 3, (repeated ∩ Ioc (i * 2) ((i + 1) * 2)).card ^ 2) = 8 ∧
    (repeated ∩ Icc 1 (3 * 2)).card + 2 * ∑ d ∈ Ico 1 2, (differenceStarts repeated d).card = 8 := by
  decide

-- An interval at depth eleven forces the choice of a later endpoint.
private lemma differenceStarts_Icc_one (L d : ℕ) :
    differenceStarts (Icc 1 L) d = Icc 1 (L - d) := by
  ext x
  simp only [differenceStarts, mem_filter, mem_Icc]
  omega

example :
    let L : ℕ := 4 ^ 11
    let S := Icc 1 L
    let g := L - 1
    (∀ d, 1 ≤ d → d < L → (differenceStarts S d).card ≤ g) ∧
      4 * (3 * g + 1) * L < 12 * (S ∩ Icc 1 L).card ^ 2 ∧
      12 * (S ∩ Icc 1 (4 ^ 12)).card ^ 2 ≤ 4 * (3 * g + 1) * 4 ^ 12 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro d hd _
    rw [differenceStarts_Icc_one, Nat.card_Icc]
    omega
  · rw [inter_self, Nat.card_Icc]
    norm_num
  · rw [inter_eq_left.mpr (Icc_subset_Icc_right (by norm_num)), Nat.card_Icc]
    norm_num

#print axioms ErdosSwarm.Erdos39.sum_sq_block_counts_le_differenceStarts
#print axioms ErdosSwarm.Erdos39.exists_sparse_pow_four_prefix_of_difference_sum
#print axioms ErdosSwarm.Erdos39.exists_sparse_pow_four_prefix_of_bounded_differences

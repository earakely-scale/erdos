import ErdosSwarm.Erdos28FourfoldMass
import ErdosSwarm.Erdos39BoundedDifferences

/-!
# Prefix counts at several scales and fourfold sums for Erdős problem 28

Count the points of `A` below `L, 4L, …, 4^m L`. The four-adic block estimate for
Erdős #39 bounds the weighted sum of their squared counts by the number of pairs
at distances below `L`. At each positive distance we can count one pair for free.
Each additional pair gives a repeated difference, to which the fourfold square
mass estimate applies.
-/

namespace ErdosSwarm.Erdos28

open Finset
open Erdos530Gap (differenceStarts)
open scoped Classical

private theorem four_mul_short_differenceStarts_le (A : Set ℕ) {S : Finset ℕ} {L X : ℕ}
    (hL : L ≤ X) (hS : S ⊆ range X) (hA : (S : Set ℕ) ⊆ A) :
    4 * (∑ d ∈ Ico 1 L, (differenceStarts S d).card) ≤
      4 * (L - 1) + 4 * S.card + fourfoldSquareMass A (2 * X) := by
  have starts : ∑ d ∈ Ico 1 L, (differenceStarts S d).card ≤
      (L - 1) + ∑ d ∈ Ico 1 L, (differenceStarts S d).card.choose 2 := calc
    _ ≤ ∑ d ∈ Ico 1 L, (1 + (differenceStarts S d).card.choose 2) := by
      apply sum_le_sum
      intro d _
      cases (differenceStarts S d).card with
      | zero => decide
      | succ k => simp [Nat.choose_succ_succ, Nat.add_left_comm]
    _ = _ := by simp [sum_add_distrib]
  have more : ∑ d ∈ Ico 1 L, (differenceStarts S d).card.choose 2 ≤
      ∑ d ∈ Ico 1 X, (differenceStarts S d).card.choose 2 :=
    sum_le_sum_of_subset (Ico_subset_Ico_right hL)
  have mass := four_mul_sum_choose_differenceStarts_le A hS hA
  omega

/-- The fourfold square mass below twice the largest cutoff controls the
squared strict-prefix counts at every four-adic scale from `L` to `4^m L`. -/
theorem sum_sq_prefixCount_four_adic_le_fourfoldSquareMass (A : Set ℕ) (L m : ℕ) :
    ∑ j ∈ range (m + 1), (prefixCount A (4 ^ j * L) : ℝ) ^ 2 / (4 : ℝ) ^ j ≤
      12 * (prefixCount A (4 ^ m * L) : ℝ) + 8 * ((L - 1 : ℕ) : ℝ) +
        2 * (fourfoldSquareMass A (2 * (4 ^ m * L)) : ℝ) := by
  let X := 4 ^ m * L
  let S := (range X).filter (· ∈ A)
  have hS : S ⊆ range X := filter_subset _ _
  have count (n : ℕ) (hn : n ≤ X) : (S ∩ range n).card = prefixCount A n := by
    rw [← Set.ncard_coe_finset, prefixCount]
    congr 1
    ext a
    simp only [S, mem_coe, mem_inter, mem_filter, mem_range, Set.mem_inter_iff, Set.mem_Iio]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.trans_le hn, h.1⟩, h.2⟩⟩
  have cardS : S.card = prefixCount A X := by
    simpa only [inter_eq_left.mpr hS] using count X le_rfl
  have hL : L ≤ X := Nat.le_mul_of_pos_left _ (by positivity)
  have short := four_mul_short_differenceStarts_le A hL hS (fun _ ha => (mem_filter.mp ha).2)
  have bound : 4 * (S.card + 2 * ∑ d ∈ Ico 1 L, (differenceStarts S d).card) ≤
      12 * prefixCount A X + 8 * (L - 1) + 2 * fourfoldSquareMass A (2 * X) := by omega
  calc
    _ = ∑ j ∈ range (m + 1), ((S ∩ range (4 ^ j * L)).card : ℝ) ^ 2 / (4 : ℝ) ^ j := by
      apply sum_congr rfl
      intro j hj
      have hjm := Nat.le_of_lt_succ (mem_range.mp hj)
      rw [count _ (Nat.mul_le_mul_right L (Nat.pow_le_pow_right (by decide) hjm))]
    _ ≤ _ := (Erdos39.sum_sq_four_adic_counts_le_differenceStarts S L m).trans
      (by exact_mod_cast bound)

end ErdosSwarm.Erdos28

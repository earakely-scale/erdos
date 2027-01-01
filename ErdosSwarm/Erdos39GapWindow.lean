import ErdosSwarm.Erdos39BoundedDifferences
import ErdosSwarm.Erdos39SparsePrefix

/-!
# Short differences forced by several dense Sidon prefixes

The difference-start estimate in Erdos39BoundedDifferences counts
distinct gaps when the set is Sidon. We can use any subinterval of
the four-adic scales, even after cutting away an initial segment.
-/

namespace ErdosSwarm.Erdos39

open Finset
open Erdos530Gap (differenceStarts)

/-- Positive differences less than L, counted without multiplicity. -/
def shortGaps (S : Finset ℕ) (L : ℕ) : Finset ℕ :=
  (Ico 1 L).filter fun d => (differenceStarts S d).Nonempty

theorem mem_shortGaps {S : Finset ℕ} {L d : ℕ} :
    d ∈ shortGaps S L ↔ 1 ≤ d ∧ d < L ∧ ∃ x ∈ S, x + d ∈ S := by
  rw [shortGaps, mem_filter, mem_Ico, and_assoc]
  simp only [Finset.Nonempty, differenceStarts, mem_filter]

theorem card_shortGaps {S : Finset ℕ} (hS : IsSidon (S : Set ℕ)) (L : ℕ) :
    (shortGaps S L).card = ∑ d ∈ Ico 1 L, (differenceStarts S d).card := by
  rw [shortGaps, card_filter]
  refine sum_congr rfl fun d hd => ?_
  have hd' := (mem_Ico.mp hd).1
  split
  · next h =>
    refine le_antisymm (one_le_card.mpr h) (card_le_one.mpr fun x hx y hy => ?_)
    obtain ⟨hx, hx'⟩ := mem_filter.mp hx
    obtain ⟨hy, hy'⟩ := mem_filter.mp hy
    exact (Finset.IsSidon.eq_of_tsub hS hx' hx hy' hy (by omega) (by omega) (by simp)).2
  · next h => rw [not_nonempty_iff_eq_empty.mp h, card_empty]

/-- A common lower bound on normalized squared counts forces
many distinct short differences unless the diagonal term suffices. -/
theorem dense_prefixes_le_shortGaps {S : Finset ℕ} (hS : IsSidon (S : Set ℕ))
    {L a b : ℕ} {δ t : ℝ} (ht : 0 ≤ t)
    (h : ∀ j ∈ Icc a b, δ * 4 ^ j ≤ t * ((S ∩ range (4 ^ j * L)).card : ℝ) ^ 2) :
    ((b + 1 - a : ℕ) : ℝ) * δ ≤ 4 * t * (S.card + 2 * ((shortGaps S L).card : ℝ)) := by
  let F (j : ℕ) := ((S ∩ range (4 ^ j * L)).card : ℝ) ^ 2 / (4 : ℝ) ^ j
  have sub : Icc a b ⊆ range (b + 1) := fun _ hj =>
    mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hj).2)
  calc
    _ = ∑ _j ∈ Icc a b, δ := by rw [sum_const, nsmul_eq_mul, Nat.card_Icc]
    _ ≤ ∑ j ∈ Icc a b, t * F j := by
      refine sum_le_sum fun j hj => ?_
      unfold F
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      exact h j hj
    _ ≤ t * ∑ j ∈ range (b + 1), F j := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg sub (by intros; unfold F; positivity)) ht
    _ ≤ _ := by
      have hb := sum_sq_four_adic_counts_le_differenceStarts S L b
      rw [← card_shortGaps hS] at hb
      push_cast at hb
      exact (mul_le_mul_of_nonneg_left hb ht).trans_eq (by ring)

end ErdosSwarm.Erdos39

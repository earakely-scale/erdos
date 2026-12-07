import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring

/-!
# Counting edges of a rank-two sunflower obstruction

Let `T` be a family of pairs with maximum degree at most `d`. Suppose every pair
avoiding a set of points `U` lies in one of the blocks `B ∈ P`, and
`|U| + ∑ B ∈ P, ⌊|B|/2⌋ ≤ m`. Then `T` has at most
`d m + ⌊d/2⌋ ⌊m/⌈d/2⌉⌋` members. The blocks may overlap.

This is the counting step in the Chvátal–Hanson bound. A point of `U` accounts
for at most `d` pairs. A block with `q = ⌊|B|/2⌋` accounts for at most `d q`
pairs when `q < ⌈d/2⌉`, by counting all pairs in the block. In larger blocks
the degree bound allows at most `⌊d/2⌋` extra pairs per block.
When `m = d`, the resulting edge count is at most `d² + d` for even `d`
and `d² + ⌊d/2⌋` for odd `d`.
-/

namespace ErdosSwarm.Erdos20

open Finset

variable {α : Type*} [DecidableEq α]

/-- Bound the pairs inside one block using both the degree bound and the number
of two-element subsets of the block. -/
private theorem card_block_le {B : Finset α} {E : Finset (Finset α)} {d : ℕ}
    (hd : 0 < d) (hE : E ⊆ B.powersetCard 2)
    (hdeg : ∀ x ∈ B, (E.filter (x ∈ ·)).card ≤ d) :
    E.card ≤ d * (B.card / 2) + (d / 2) * ((B.card / 2) / ((d + 1) / 2)) := by
  by_cases hsmall : B.card / 2 < (d + 1) / 2
  · have hpred : B.card - 1 ≤ 2 * (B.card / 2) := by omega
    have hpairs : B.card.choose 2 ≤ B.card * (B.card / 2) := by
      rw [Nat.choose_two_right]
      have h := Nat.mul_le_mul_left B.card hpred
      have heq : B.card * (2 * (B.card / 2)) = 2 * (B.card * (B.card / 2)) := by ring
      omega
    calc
      E.card ≤ B.card.choose 2 := by simpa only [card_powersetCard] using card_le_card hE
      _ ≤ B.card * (B.card / 2) := hpairs
      _ ≤ d * (B.card / 2) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := Nat.le_add_right _ _
  · have hinc : E.card * 2 ≤ B.card * d := by
      refine card_mul_le_card_mul (fun e x => x ∈ e) ?_ hdeg
      intro e he
      obtain ⟨heB, hecard⟩ := mem_powersetCard.mp (hE he)
      simp only [bipartiteAbove, filter_mem_eq_inter, inter_eq_right.mpr heB, hecard, le_refl]
    have hround : B.card * d ≤ 2 * (d * (B.card / 2)) + d := calc
      B.card * d ≤ (2 * (B.card / 2) + 1) * d := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
    have hdiv : 1 ≤ (B.card / 2) / ((d + 1) / 2) := by
      apply (Nat.le_div_iff_mul_le (by omega : 0 < (d + 1) / 2)).2
      simpa only [one_mul] using Nat.le_of_not_gt hsmall
    calc
      E.card ≤ d * (B.card / 2) + d / 2 := by omega
      _ ≤ _ := Nat.add_le_add_left (by simpa using Nat.mul_le_mul_left (d / 2) hdiv) _

/-- The rank-two edge bound from a separator and a family of covering blocks. -/
theorem card_le_of_rank_two_barrier {T P : Finset (Finset α)} {U : Finset α} {d m : ℕ}
    (hd : 0 < d) (hpair : ∀ e ∈ T, e.card = 2)
    (hdegree : ∀ x, (T.filter (x ∈ ·)).card ≤ d)
    (hbudget : U.card + (∑ B ∈ P, B.card / 2) ≤ m)
    (hcover : ∀ e ∈ T, Disjoint e U → ∃ B ∈ P, e ⊆ B) :
    T.card ≤ d * m + (d / 2) * (m / ((d + 1) / 2)) := by
  let stars (x : α) := T.filter (x ∈ ·)
  let inside (B : Finset α) := T.filter (· ⊆ B)
  have hsub : T ⊆ U.biUnion stars ∪ P.biUnion inside := by
    intro e he
    by_cases h : Disjoint e U
    · obtain ⟨B, hB, heB⟩ := hcover e he h
      exact mem_union_right _ (mem_biUnion.mpr ⟨B, hB, mem_filter.mpr ⟨he, heB⟩⟩)
    · obtain ⟨x, hxe, hxU⟩ := not_disjoint_iff.mp h
      exact mem_union_left _ (mem_biUnion.mpr ⟨x, hxU, mem_filter.mpr ⟨he, hxe⟩⟩)
  have hstars : (U.biUnion stars).card ≤ d * U.card := calc
    _ ≤ ∑ x ∈ U, (stars x).card := card_biUnion_le
    _ ≤ ∑ _x ∈ U, d := sum_le_sum fun x _ => hdegree x
    _ = _ := by simp [Nat.mul_comm]
  let c := (d + 1) / 2
  have hblock (B : Finset α) :
      (inside B).card ≤ d * (B.card / 2) + (d / 2) * ((B.card / 2) / c) := by
    apply card_block_le hd
    · intro e he
      obtain ⟨heT, heB⟩ := mem_filter.mp he
      exact mem_powersetCard.mpr ⟨heB, hpair e heT⟩
    · intro x _
      exact (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (hdegree x)
  have hquot : (∑ B ∈ P, (B.card / 2) / c) ≤ m / c := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < (d + 1) / 2)).2
    rw [sum_mul]
    exact (sum_le_sum fun B _ => Nat.div_mul_le_self (B.card / 2) c).trans (by omega)
  calc
    T.card ≤ (U.biUnion stars ∪ P.biUnion inside).card := card_le_card hsub
    _ ≤ (U.biUnion stars).card + (P.biUnion inside).card := card_union_le _ _
    _ ≤ d * U.card + ∑ B ∈ P, (inside B).card := Nat.add_le_add hstars card_biUnion_le
    _ ≤ d * U.card + ∑ B ∈ P, (d * (B.card / 2) + (d / 2) * ((B.card / 2) / c)) :=
      Nat.add_le_add_left (sum_le_sum fun B _ => hblock B) _
    _ = d * (U.card + ∑ B ∈ P, B.card / 2) + (d / 2) * ∑ B ∈ P, (B.card / 2) / c := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, Nat.mul_add, Nat.add_assoc]
    _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left d hbudget) (Nat.mul_le_mul_left _ hquot)

end ErdosSwarm.Erdos20

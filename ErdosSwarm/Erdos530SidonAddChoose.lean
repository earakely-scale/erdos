import FormalConjecturesForMathlib.Combinatorics.Basic
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-!
# Counting overlaps of Sidon translates (Erdős problem 530)

Two distinct shifts give translates with at most one common point, since
the difference of the shifts determines an ordered pair in the Sidon set.
For the integer version of this uniqueness fact see Phal and Gemini,
*An Upper Bound Below √N for Guaranteed Sidon Subsets of N-Element Sets*, §2.1.
-/

namespace ErdosSwarm

open Finset
open scoped Pointwise

/-- In forming the sumset of a Sidon set `A` with `B`, at most one sum is lost
per unordered pair of distinct elements of `B`. -/
theorem card_mul_card_le_card_add_add_choose {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} (hA : IsSidon (A : Set G)) (B : Finset G) :
    A.card * B.card ≤ (A + B).card + B.card.choose 2 := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert b B hb ih =>
    let overlap := fun c => (A + {b}) ∩ (A + {c})
    have hone (c) (hc : c ∈ B) : (overlap c).card ≤ 1 := by
      rw [card_le_one]
      simp only [overlap, mem_inter, mem_add, mem_singleton, exists_eq_left]
      rintro _ ⟨⟨a, ha, rfl⟩, a', ha', hx⟩ _ ⟨⟨d, hd, rfl⟩, d', hd', hy⟩
      have heq : a - a' = d - d' := calc
        a - a' = c - b := sub_eq_sub_iff_add_eq_add.mpr (hx.symm.trans (add_comm _ _))
        _ = d - d' := sub_eq_sub_iff_add_eq_add.mpr ((add_comm _ _).trans hy)
      rcases hA a ha d hd d' hd' a' ha' (sub_eq_sub_iff_add_eq_add.mp heq) with h | h
      · rw [h.1]
      · rw [h.1] at hx
        exact (hb (add_left_cancel hx ▸ hc)).elim
    have hbound : ((A + {b}) ∩ (A + B)).card ≤ B.card := calc
      _ ≤ (B.biUnion overlap).card := by
        apply card_le_card
        intro x hx
        obtain ⟨hxb, hxB⟩ := mem_inter.mp hx
        obtain ⟨a, ha, c, hc, rfl⟩ := mem_add.mp hxB
        exact mem_biUnion.mpr ⟨c, hc, mem_inter.mpr ⟨hxb, add_mem_add ha (mem_singleton_self c)⟩⟩
      _ ≤ B.card := by simpa using card_biUnion_le_card_mul B overlap 1 hone
    have hcard := card_union_add_card_inter (A + {b}) (A + B)
    rw [card_add_singleton] at hcard
    rw [card_insert_of_notMem hb, ← singleton_union, add_union, Nat.mul_succ,
      Nat.choose_succ_succ, Nat.choose_one_right, show Nat.succ 1 = 2 from rfl]
    omega

end ErdosSwarm

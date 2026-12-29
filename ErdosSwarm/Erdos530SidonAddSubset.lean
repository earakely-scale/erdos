import FormalConjecturesForMathlib.Combinatorics.Basic
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic

/-!
# Adding a subset of a Sidon set (Erdős problem 530)

For `B ⊆ A`, the only repeated sums in `A + B` arise from swapping two distinct
elements of `B`. We use the semigroup definition of Sidon from Bailleul and Riblet,
*On the largest Sidon subset in a finite subset of ℝ^N*, §1.
-/

namespace ErdosSwarm

open Finset
open scoped Pointwise

/-- The sumset bound for a Sidon set is sharp when the second summand is a subset. -/
theorem card_add_add_choose_of_isSidon_of_subset {M : Type*} [AddCommMonoid M] [DecidableEq M]
    {A B : Finset M} (hA : IsSidon (A : Set M)) (hB : B ⊆ A) :
    (A + B).card + B.card.choose 2 = A.card * B.card := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert b B hb ih =>
    obtain ⟨hbA, hBA⟩ := insert_subset_iff.mp hB
    -- Translation by b is injective on A even without cancellation in M.
    have htranslate (S : Finset M) (hS : S ⊆ A) : (S + {b}).card = S.card := by
      rw [show S + {b} = S.image (· + b) from image₂_singleton_right]
      apply card_image_of_injOn
      intro x hx y hy h
      rcases hA x (hS hx) y (hS hy) b hbA b hbA h with hxy | hxy
      · exact hxy.1
      · exact hxy.1.trans hxy.2
    have hoverlap : (A + {b}) ∩ (A + B) = B + {b} := by
      ext x
      simp only [mem_inter, mem_add, mem_singleton, exists_eq_left]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, d, hd, c, hc, heq⟩
        rcases hA d hd a ha c (hBA hc) b hbA heq with h | h
        · exact (hb (h.2 ▸ hc)).elim
        · exact ⟨c, hc, by rw [h.2]⟩
      · rintro ⟨c, hc, rfl⟩
        exact ⟨⟨c, hBA hc, rfl⟩, b, hbA, c, hc, add_comm _ _⟩
    have hcard := card_union_add_card_inter (A + {b}) (A + B)
    rw [hoverlap, htranslate B hBA, htranslate A Subset.rfl] at hcard
    specialize ih hBA
    rw [card_insert_of_notMem hb, ← singleton_union, add_union, Nat.mul_succ,
      Nat.choose_succ_succ, Nat.choose_one_right, show Nat.succ 1 = 2 from rfl]
    omega

end ErdosSwarm

import FormalConjecturesForMathlib.Combinatorics.Basic
import Mathlib.Data.ZMod.Basic

/-! # A cardinality bound for cyclic Sidon sets in Erdős problem 530 -/

namespace ErdosSwarm

/-- In a Sidon set, the difference of two distinct elements determines the ordered pair. -/
theorem sidon_injOn_sub_offDiag {G : Type*} [AddCommGroup G] {A : Set G} (hA : IsSidon A) :
    A.offDiag.InjOn (fun p => p.1 - p.2) := by
  rintro ⟨a, b⟩ ⟨ha, hb, hab⟩ ⟨c, d⟩ ⟨hc, hd, _⟩ heq
  rcases hA a ha c hc d hd b hb (sub_eq_sub_iff_add_eq_add.mp heq) with h | h
  · exact Prod.ext h.1 h.2.symm
  · exact (hab h.1).elim

namespace Erdos530

open Finset

/-- Each ordered pair of distinct elements of a Sidon set gives a different nonzero residue. -/
theorem sidon_zmod_card_mul_pred_le {m : ℕ} [NeZero m] (S : Finset (ZMod m))
    (hS : IsSidon (S : Set (ZMod m))) : S.card * (S.card - 1) ≤ m - 1 := by
  calc
    S.card * (S.card - 1) = S.offDiag.card := by rw [offDiag_card, Nat.mul_sub_one]
    _ ≤ (univ.erase (0 : ZMod m)).card := by
      apply card_le_card_of_injOn (fun p => p.1 - p.2)
      · intro p hp
        exact mem_erase.mpr ⟨sub_ne_zero.mpr (mem_offDiag.mp hp).2.2, mem_univ _⟩
      · simpa only [coe_offDiag] using sidon_injOn_sub_offDiag hS
    _ = m - 1 := by rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card]

/-- The square of the predecessor of a cyclic Sidon set's cardinality is below the modulus. -/
theorem sidon_zmod_pred_card_sq_lt {m : ℕ} [NeZero m] (S : Finset (ZMod m))
    (hS : IsSidon (S : Set (ZMod m))) : (S.card - 1) ^ 2 < m := by
  calc
    (S.card - 1) ^ 2 ≤ S.card * (S.card - 1) := by
      simpa only [pow_two] using Nat.mul_le_mul_right (S.card - 1) (Nat.sub_le S.card 1)
    _ ≤ m - 1 := sidon_zmod_card_mul_pred_le S hS
    _ < m := Nat.sub_lt (NeZero.pos m) Nat.zero_lt_one

end Erdos530

end ErdosSwarm

import ErdosSwarm.Erdos530SidonDiff
import Mathlib.Combinatorics.Additive.Energy

/-!
# Sumsets with a Sidon summand (Erdős problem 530)

In a collision `a + c = b + d` with `a ≠ b`, the ordered pair `(c, d)` determines
`(a, b)` because `a - b = d - c` is nonzero. For a related second moment count
over the integers see Phal and Gemini, *An Upper Bound Below √N for Guaranteed
Sidon Subsets of N-Element Sets*, §4, proof of the bound on the low-representation
exceptional set.
-/

namespace ErdosSwarm

open Finset
open scoped Pointwise

/-- A Sidon set `A` satisfies `|A|² |B| ≤ |A + B| (|A| + |B| - 1)` for every finite `B`. -/
theorem card_sq_mul_card_le_of_isSidon {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} (hA : IsSidon (A : Set G)) (B : Finset G) :
    A.card ^ 2 * B.card ≤ (A + B).card * (A.card + B.card - 1) := by
  obtain hB | hB := Nat.eq_zero_or_pos B.card
  · simp [hB]
  suffices h : A.addEnergy B ≤ (A.card + B.card - 1) * B.card by
    apply Nat.le_of_mul_le_mul_right _ hB
    rw [mul_assoc, ← sq, mul_assoc]
    exact (le_card_add_mul_addEnergy A B).trans (Nat.mul_le_mul_left _ h)
  -- Split the collisions according to whether the two elements of A agree.
  rw [Nat.add_sub_assoc hB, add_mul, Nat.sub_one_mul, ← card_product, ← offDiag_card,
    addEnergy, ← card_filter_add_card_filter_not (fun x => x.1.1 = x.1.2)]
  apply Nat.add_le_add
  · -- On the diagonal, record one element from each set.
    apply card_le_card_of_injOn (fun x => (x.1.1, x.2.1))
    · simp only [Set.MapsTo, mem_coe, mem_filter, mem_product, and_imp]
      intro x ha _ hc _ _ _
      exact ⟨ha, hc⟩
    · simp only [Set.InjOn, mem_coe, mem_filter, Prod.forall, Prod.mk.injEq, and_imp]
      rintro a b c d _ h rfl a' b' c' d' _ h' rfl rfl rfl
      exact ⟨⟨rfl, rfl⟩, rfl, (add_left_cancel h).symm.trans (add_left_cancel h')⟩
  · -- Off the diagonal, record just the distinct elements of B in order.
    apply card_le_card_of_injOn Prod.snd
    · simp only [Set.MapsTo, mem_coe, mem_filter, mem_product, mem_offDiag, Prod.forall, and_imp]
      intro a b c d _ _ hc hd h hab
      exact ⟨hc, hd, fun hcd => hab (add_right_cancel (hcd ▸ h))⟩
    · simp only [Set.InjOn, mem_coe, mem_filter, mem_product, Prod.forall, Prod.mk.injEq, and_imp]
      rintro a b c d ha hb _ _ h hab a' b' c' d' ha' hb' _ _ h' hab' rfl rfl
      refine ⟨Prod.mk.inj ?_, rfl, rfl⟩
      apply isSidon_iff_injOn_sub.mp hA ⟨ha, hb, hab⟩ ⟨ha', hb', hab'⟩
      calc
        a - b = d - c := sub_eq_sub_iff_add_eq_add.mpr (h.trans (add_comm b d))
        _ = a' - b' := sub_eq_sub_iff_add_eq_add.mpr ((add_comm d b').trans h'.symm)

end ErdosSwarm

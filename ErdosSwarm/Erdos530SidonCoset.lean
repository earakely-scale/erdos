import ErdosSwarm.Erdos530SidonDiff
import Mathlib.GroupTheory.Coset.Card

/-!
# Sidon sets in a coset of a finite subgroup (Erdős Problem 530)

The difference of two points of a coset lies in the subgroup. Ordered pairs of
different points of a Sidon set give distinct nonzero differences. For the integer version
of this observation, see Phal and Gemini, *An Upper Bound Below √N for Guaranteed Sidon
Subsets of N-Element Sets*, §2.1.
-/

namespace ErdosSwarm

/-- A Sidon set in a coset of a finite subgroup `H` satisfies `|A| (|A| - 1) < |H|`. -/
theorem card_mul_pred_lt_card_of_isSidon_coset {G : Type*} [AddCommGroup G] (H : AddSubgroup G)
    [Finite H] {A : Finset G} (hA : IsSidon (A : Set G)) {g : G} (hg : ∀ a ∈ A, a - g ∈ H) :
    A.card * (A.card - 1) < Nat.card H := by
  classical
  let := Fintype.ofFinite H
  let d : A.offDiag → H := fun p => ⟨p.val.1 - p.val.2, by
    obtain ⟨ha, hb, -⟩ := Finset.mem_offDiag.1 p.prop
    simpa only [sub_sub_sub_cancel_right] using H.sub_mem (hg _ ha) (hg _ hb)⟩
  have hinj : Function.Injective d := by
    intro p q heq
    exact Subtype.ext (isSidon_iff_injOn_sub.mp hA (Finset.mem_offDiag.mp p.prop)
      (Finset.mem_offDiag.mp q.prop) (congrArg Subtype.val heq))
  have hzero : (0 : H) ∉ Set.range d := by
    rintro ⟨p, hp⟩
    exact (Finset.mem_offDiag.mp p.prop).2.2 (sub_eq_zero.mp (congrArg Subtype.val hp))
  rw [Nat.card_eq_fintype_card]
  simpa only [Fintype.card_coe, Finset.offDiag_card, Nat.mul_sub_one] using
    Fintype.card_lt_of_injective_of_notMem d hinj hzero

end ErdosSwarm

import FormalConjecturesForMathlib.Combinatorics.Basic
import Mathlib.Algebra.Order.Chebyshev

/-!
# Incidences in the sum graph of a Sidon set (Erdős Problem 530)

Join `x ∈ X` to `y ∈ Y` when `x + y` lies in a Sidon set `S`. Two different points of `Y`
have at most one common neighbour, so the Kővári–Sós–Turán count bounds the number of edges.
-/

namespace ErdosSwarm

/-- If `N` pairs of `X × Y` have their sum in a Sidon set, then
`N ^ 2 ≤ |X| (N + |Y| (|Y| - 1))`. -/
theorem card_filter_add_mem_sq_le_of_isSidon {G : Type*} [AddCommGroup G] {S : Set G}
    [DecidablePred (· ∈ S)] (hS : IsSidon S) (X Y : Finset G) :
    ((X ×ˢ Y).filter fun p => p.1 + p.2 ∈ S).card ^ 2 ≤
      X.card * (((X ×ˢ Y).filter fun p => p.1 + p.2 ∈ S).card + Y.card * (Y.card - 1)) := by
  classical
  let D : G → Finset G := fun x => Y.filter fun y => x + y ∈ S
  have hN : ((X ×ˢ Y).filter fun p => p.1 + p.2 ∈ S).card = ∑ x ∈ X, (D x).card := by
    simp only [D, Finset.card_filter, Finset.sum_product]
  have hoff : ∑ x ∈ X, (D x).offDiag.card ≤ Y.card * (Y.card - 1) := by
    rw [← Finset.card_sigma, Nat.mul_sub_one, ← Finset.offDiag_card]
    refine Finset.card_le_card_of_injOn (fun q => q.2) ?_ ?_
    · rintro ⟨x, y, z⟩ h
      simp only [D, Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_offDiag,
        Finset.mem_filter] at h ⊢
      exact ⟨h.2.1.1, h.2.2.1.1, h.2.2.2⟩
    · rintro ⟨x, y, z⟩ h ⟨x', y', z'⟩ h' heq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      simp only [D, Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_offDiag,
        Finset.mem_filter] at h h'
      have hx : x = x' := by
        rcases hS _ h.2.1.2 _ h.2.2.1.2 _ h'.2.2.1.2 _ h'.2.1.2 (by abel) with e | e
        · exact absurd (add_left_cancel e.1) h.2.2.2
        · exact add_right_cancel e.1
      rw [hx]
  have hsq : ∑ x ∈ X, (D x).card ^ 2 = ∑ x ∈ X, (D x).card + ∑ x ∈ X, (D x).offDiag.card := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.offDiag_card, sq, Nat.add_sub_cancel' (Nat.le_mul_self _)]
  rw [hN]
  exact sq_sum_le_card_mul_sum_sq.trans
    (Nat.mul_le_mul_left _ (hsq.le.trans (Nat.add_le_add_left hoff _)))

end ErdosSwarm

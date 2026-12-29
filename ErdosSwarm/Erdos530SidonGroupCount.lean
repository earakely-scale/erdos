import ErdosSwarm.Erdos530SidonDiff

/-!
# Counting differences of a Sidon set in a finite abelian group (Erdős Problem 530)

The ordered pairs of distinct elements of a Sidon set `A` have pairwise distinct differences, and
none of these differences is zero. So a finite abelian group containing `A` has more than
`|A| (|A| - 1)` elements.
-/

namespace ErdosSwarm

/-- A Sidon set `A` in a finite abelian group `G` satisfies `|A| (|A| - 1) < |G|`. -/
theorem card_mul_pred_lt_card_of_isSidon {G : Type*} [AddCommGroup G] [Fintype G]
    {A : Finset G} (hA : IsSidon (A : Set G)) :
    A.card * (A.card - 1) < Fintype.card G := by
  classical
  have hinj : Set.InjOn (fun x : G × G => x.1 - x.2) (A.offDiag : Set (G × G)) := by
    rw [Finset.coe_offDiag]
    exact isSidon_iff_injOn_sub.1 hA
  have h0 : (0 : G) ∉ A.offDiag.image fun x : G × G => x.1 - x.2 := by
    intro h
    obtain ⟨x, hx, hx0⟩ := Finset.mem_image.1 h
    exact (Finset.mem_offDiag.1 hx).2.2 (sub_eq_zero.1 hx0)
  have hlt := Finset.card_lt_univ_of_notMem h0
  rwa [Finset.card_image_of_injOn hinj, Finset.offDiag_card, ← Nat.mul_sub_one] at hlt

end ErdosSwarm

import ErdosSwarm.Erdos530SidonDiff

/-!
# Counting differences of two Sidon sets (Erdős Problem 530)

Each nonzero difference of a Sidon set determines one ordered pair. For the integer
case see Phal and Gemini, *An Upper Bound Below √N for Guaranteed Sidon Subsets of
N-Element Sets*, §2.1. If two Sidon sets share no nonzero difference, we can count
both families of pairs together in the group with zero removed.
-/

namespace ErdosSwarm

/-- Two Sidon sets with disjoint nonzero differences have fewer than `|G|` ordered
pairs of distinct elements in total. -/
theorem card_mul_pred_add_lt_card_of_isSidon {G : Type*} [AddCommGroup G] [Fintype G]
    {A B : Finset G} (hA : IsSidon (A : Set G)) (hB : IsSidon (B : Set G))
    (hAB : ∀ a ∈ A, ∀ a' ∈ A, ∀ b ∈ B, ∀ b' ∈ B, a - a' = b - b' → a = a') :
    A.card * (A.card - 1) + B.card * (B.card - 1) < Fintype.card G := by
  classical
  let D (S : Finset G) := S.offDiag.image fun x => x.1 - x.2
  have count (S : Finset G) (hS : IsSidon (S : Set G)) :
      (D S).card = S.card * (S.card - 1) := by
    have hinj : Set.InjOn (fun x : G × G => x.1 - x.2) (S.offDiag : Set (G × G)) := by
      rw [Finset.coe_offDiag]
      exact isSidon_iff_injOn_sub.mp hS
    unfold D
    rw [Finset.card_image_of_injOn hinj, Finset.offDiag_card, Nat.mul_sub_one]
  have hzero (S : Finset G) : (0 : G) ∉ D S := by
    intro h
    obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp h
    exact (Finset.mem_offDiag.mp hx).2.2 (sub_eq_zero.mp heq)
  have hdisj : Disjoint (D A) (D B) := by
    refine Finset.disjoint_left.mpr fun d hdA hdB => ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hdA
    obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp hdB
    obtain ⟨ha, ha', hne⟩ := Finset.mem_offDiag.mp hx
    obtain ⟨hb, hb', _⟩ := Finset.mem_offDiag.mp hy
    exact hne (hAB _ ha _ ha' _ hb _ hb' heq.symm)
  rw [← count A hA, ← count B hB, ← Finset.card_union_of_disjoint hdisj]
  exact Finset.card_lt_univ_of_notMem (x := 0) fun h =>
    (Finset.mem_union.mp h).elim (hzero A) (hzero B)

end ErdosSwarm

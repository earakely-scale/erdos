import ErdosSwarm.Erdos530SidonDiff

/-!
# Sidon pairs in cosets of a finite subgroup (Erdős Problem 530)

Count ordered pairs of distinct elements of a Sidon set that lie in the same coset
of `H`. Even across different cosets, these pairs give distinct nonzero elements
of `H` by subtraction. For uniqueness of nonzero differences over
the integers, see Phal and Gemini, *An Upper Bound Below √N for Guaranteed Sidon
Subsets of N-Element Sets*, §2.1.
-/

namespace ErdosSwarm

/-- Fewer than `|H|` ordered pairs of distinct elements of a Sidon set differ by an element of `H`. -/
theorem card_offDiag_filter_sub_mem_lt_of_isSidon {G : Type*} [AddCommGroup G]
    {A : Finset G} (hA : IsSidon (A : Set G)) (H : AddSubgroup G) [Finite H]
    [DecidableEq G] [DecidablePred (· ∈ H)] :
    (A.offDiag.filter fun x => x.1 - x.2 ∈ H).card < Nat.card H := by
  have hfin : (H : Set G).Finite := Set.toFinite _
  have hzero : (0 : G) ∈ hfin.toFinset := hfin.mem_toFinset.mpr H.zero_mem
  refine lt_of_le_of_lt ?_ ((Finset.card_erase_lt_of_mem hzero).trans_eq
    (Nat.card_eq_card_finite_toFinset hfin).symm)
  apply Finset.card_le_card_of_injOn (fun x => x.1 - x.2)
  · intro x hx
    obtain ⟨hpair, hmem⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_erase.mpr ⟨sub_ne_zero.mpr (Finset.mem_offDiag.mp hpair).2.2,
      hfin.mem_toFinset.mpr hmem⟩
  · exact (isSidon_iff_injOn_sub.mp hA).mono fun _ hx =>
      Finset.mem_offDiag.mp (Finset.mem_filter.mp hx).1

end ErdosSwarm

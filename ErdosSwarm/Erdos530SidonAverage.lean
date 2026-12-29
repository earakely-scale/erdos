import FormalConjecturesForMathlib.Combinatorics.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Sidon subsets by averaging over translates (Erdős Problem 530)

In a finite abelian group `G`, a Sidon set `S` meets the translates of any finite
set `B` in `|S||B|/|G|` elements on average, so `B` has a Sidon subset at least
that large.
-/

namespace ErdosSwarm

/-- A Sidon set `S` in a finite abelian group `G` gives every `B` a Sidon subset
with at least `|S||B|/|G|` elements. -/
theorem exists_isSidon_subset_of_isSidon {G : Type*} [AddCommGroup G] [Fintype G]
    {S : Finset G} (hS : IsSidon (S : Set G)) (B : Finset G) :
    ∃ T ⊆ B, IsSidon (T : Set G) ∧ S.card * B.card ≤ Fintype.card G * T.card := by
  classical
  let T (t : G) : Finset G := B.filter fun x => x - t ∈ S
  have hsum : ∑ t : G, (T t).card = S.card * B.card := by
    have hx (x : G) : (Finset.univ.filter fun t => x - t ∈ S).card = S.card :=
      Finset.card_equiv (Equiv.subLeft x) (by simp)
    simp only [T, Finset.card_filter]
    rw [Finset.sum_comm]
    simp only [← Finset.card_filter, hx, Finset.sum_const, smul_eq_mul, mul_comm]
  obtain ⟨t, -, ht⟩ := Finset.exists_max_image Finset.univ (fun t => (T t).card)
    ⟨(0 : G), Finset.mem_univ 0⟩
  refine ⟨T t, Finset.filter_subset _ _, ?_, ?_⟩
  · intro a ha b hb c hc d hd h
    simp only [T, Finset.coe_filter, Set.mem_ofPred_eq] at ha hb hc hd
    simpa using hS _ ha.2 _ hb.2 _ hc.2 _ hd.2 (by rw [sub_add_sub_comm, h, sub_add_sub_comm])
  · rw [← hsum]
    exact Finset.sum_le_card_nsmul _ _ _ ht

end ErdosSwarm

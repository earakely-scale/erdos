import ErdosSwarm.Erdos530SidonUnion
import Mathlib.Order.Zorn

/-!
# Maximal Sidon subsets (Erdős Problem 530)

The union of a nonempty chain of Sidon subsets of `B` is again a Sidon
subset of `B`, so Zorn's lemma applies even when `B` is infinite.
-/

namespace ErdosSwarm

/-- Every Sidon subset of `B` extends to one maximal under inclusion in `B`. -/
theorem exists_maximal_isSidon {M : Type*} [AddCommMonoid M] {S B : Set M}
    (hS : IsSidon S) (hSB : S ⊆ B) :
    ∃ T, S ⊆ T ∧ Maximal (fun U : Set M => U ⊆ B ∧ IsSidon U) T := by
  refine zorn_subset_nonempty {U : Set M | U ⊆ B ∧ IsSidon U} ?_ S ⟨hSB, hS⟩
  intro c hc hchain hne
  have : Nonempty c := hne.to_subtype
  refine ⟨⋃ U : c, U.val, ⟨?_, ?_⟩, ?_⟩
  · exact Set.iUnion_subset fun U => (hc U.property).1
  · exact isSidon_iUnion_of_directed hchain.directedOn.directed_val fun U => (hc U.property).2
  · exact fun U hU => Set.subset_iUnion Subtype.val (⟨U, hU⟩ : c)

end ErdosSwarm

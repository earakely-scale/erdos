import FormalConjecturesForMathlib.Combinatorics.Basic

/-!
# Finite subsets of Sidon sets (Erdős Problem 530)

Two distinct unordered pairs with equal sums witness a failure of the Sidon
condition on a subset of at most four elements.
-/

namespace ErdosSwarm

/-- A set is Sidon if and only if every finite subset is Sidon. -/
theorem isSidon_iff_forall_finset {M : Type*} [AddCommMonoid M] {A : Set M} :
    IsSidon A ↔ ∀ F : Finset M, (F : Set M) ⊆ A → IsSidon (F : Set M) := by
  classical
  constructor
  · exact fun hA _ hF => Set.IsSidon.subset hA hF
  · intro h a ha b hb c hc d hd
    have hF := h {a, b, c, d} (by simp [Set.insert_subset_iff, ha, hb, hc, hd])
    exact hF a (by simp) b (by simp) c (by simp) d (by simp)

end ErdosSwarm

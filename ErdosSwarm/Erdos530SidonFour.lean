import FormalConjecturesForMathlib.Combinatorics.Basic

/-!
# Testing the Sidon condition on at most four elements (Erdős Problem 530)

An equality of two pair sums involves at most four elements. Repeated summands
are allowed, as in Park, §1 (Zenodo 10.5281/zenodo.24528338).
-/

namespace ErdosSwarm

/-- A set is Sidon if and only if each of its subsets of size at most four is Sidon. -/
theorem isSidon_iff_forall_card_le_four {G : Type*} [AddCommMonoid G] {A : Set G} :
    IsSidon A ↔ ∀ S : Finset G, (S : Set G) ⊆ A → S.card ≤ 4 → IsSidon (S : Set G) := by
  classical
  constructor
  · exact fun hA _ hS _ => Set.IsSidon.subset hA hS
  · intro h a ha b hb c hc d hd
    have hS := h {a, b, c, d} (by simp [Set.insert_subset_iff, ha, hb, hc, hd])
      Finset.card_le_four
    exact hS a (by simp) b (by simp) c (by simp) d (by simp)

end ErdosSwarm

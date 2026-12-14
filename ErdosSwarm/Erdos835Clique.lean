import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Johnson
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# A clique in the Johnson graph

In the Johnson graph of Formal Conjectures' Erdős Problem 835, the `k`-subsets of a
fixed `(k + 1)`-set form a clique. This gives the lower bound `k + 1 ≤ χ(J(2k, k))`.
-/

namespace ErdosSwarm.Erdos835Clique

open SimpleGraph Finset

/-- Deleting each point of a fixed `(k + 1)`-set gives a clique of size `k + 1`. -/
theorem not_cliqueFree (n k : ℕ) (hk : 0 < k) (hkn : k < n) :
    ¬ J(n, k).CliqueFree (k + 1) := by
  obtain ⟨A, _, hA⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n)))
    (show k + 1 ≤ _ by simpa using hkn)
  let erasePoint : completeGraph A →g J(n, k) :=
    { toFun := fun a ↦ ⟨A.erase a, by simp [card_erase_of_mem a.2, hA]⟩
      map_rel' := by
        intro a b hab
        have hb : (b : Fin n) ∈ A.erase a :=
          mem_erase.mpr ⟨fun h ↦ hab (Subtype.ext h.symm), b.2⟩
        change #(A.erase a ∩ A.erase b) + 1 = k
        rw [inter_erase, inter_eq_left.mpr (erase_subset _ _),
          card_erase_of_mem hb, card_erase_of_mem a.2, hA]
        omega }
  have hclique := isNClique_map_copy_top (erasePoint.toCopy erasePoint.injective_of_top_hom)
  simpa [hA] using hclique.not_cliqueFree

/-- The clique obtained by deletion requires at least `k + 1` different colors. -/
theorem succ_le_chromaticNumber (k : ℕ) (hk : 0 < k) :
    (k : ℕ∞) + 1 ≤ J(2 * k, k).chromaticNumber := by
  have hclique := not_cliqueFree (2 * k) k hk (by omega)
  exact le_of_not_gt fun h ↦ hclique (cliqueFree_of_chromaticNumber_lt (by simpa using h))

end ErdosSwarm.Erdos835Clique

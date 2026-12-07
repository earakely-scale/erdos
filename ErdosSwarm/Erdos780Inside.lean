import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card

/-! In the sharpness colouring for Erdős #780, the first colour consists of edges
inside a block of `k * r - 1` points. Counting their union rules out a matching of size `k`. -/

namespace ErdosSwarm.Erdos780

/-- A block of fewer than `k * r` points cannot contain `k` pairwise disjoint `r`-sets. -/
theorem not_disjoint_family_of_card_lt {α : Type*} [DecidableEq α] (X : Finset α) (k r : ℕ)
    (hX : X.card < k * r) (e : Fin k → Finset α) (hsub : ∀ j, e j ⊆ X)
    (hcard : ∀ j, (e j).card = r) (hd : Pairwise fun a b ↦ Disjoint (e a) (e b)) : False := by
  apply hX.not_ge
  calc
    k * r = (Finset.univ.biUnion e).card := by
      rw [Finset.card_biUnion (hd.pairwiseDisjoint _),
        Finset.sum_const_nat (fun j _ ↦ hcard j), Finset.card_fin]
    _ ≤ X.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun j _ ↦ hsub j)

end ErdosSwarm.Erdos780

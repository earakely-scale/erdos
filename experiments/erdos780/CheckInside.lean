import ErdosSwarm

/-! Check the packing bound for Erdős #780 and specialize it to two pairs on three points. -/

open ErdosSwarm.Erdos780

example {α : Type*} [DecidableEq α] (X : Finset α) (k r : ℕ) (hX : X.card < k * r)
    (e : Fin k → Finset α) (hsub : ∀ j, e j ⊆ X) (hcard : ∀ j, (e j).card = r)
    (hd : Pairwise fun a b ↦ Disjoint (e a) (e b)) : False :=
  not_disjoint_family_of_card_lt X k r hX e hsub hcard hd

example (e : Fin 2 → Finset ℕ) (hsub : ∀ j, e j ⊆ Finset.range 3)
    (hcard : ∀ j, (e j).card = 2) : ¬ Pairwise fun a b ↦ Disjoint (e a) (e b) :=
  fun hd ↦ not_disjoint_family_of_card_lt (Finset.range 3) 2 2 (by decide) e hsub hcard hd

#print axioms ErdosSwarm.Erdos780.not_disjoint_family_of_card_lt

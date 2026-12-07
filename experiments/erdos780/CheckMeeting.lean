import ErdosSwarm

/-! Check the Erdős #780 meeting bound and its specialization to three sets and two points. -/

open ErdosSwarm.Erdos780

example {α : Type*} [DecidableEq α] (Y : Finset α) (k : ℕ) (hY : Y.card < k)
    (e : Fin k → Finset α) (hmeet : ∀ j, (e j ∩ Y).Nonempty)
    (hd : Pairwise fun a b ↦ Disjoint (e a) (e b)) : False :=
  not_disjoint_family_meeting Y k hY e hmeet hd

example (e : Fin 3 → Finset ℕ) (hd : Pairwise fun a b ↦ Disjoint (e a) (e b)) :
    ¬ ∀ j, (e j ∩ {0, 1}).Nonempty :=
  fun hmeet ↦ not_disjoint_family_meeting {0, 1} 3 (by decide) e hmeet hd

#print axioms ErdosSwarm.Erdos780.not_disjoint_family_meeting

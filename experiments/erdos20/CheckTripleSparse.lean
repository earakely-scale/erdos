import ErdosSwarm

/-! The transversal lemma and the low codegree case over arbitrary ground sets. -/

open Finset ErdosSwarm.Erdos20 ErdosSwarm.Erdos20.Triples

variable {α : Type} [DecidableEq α] {T : Finset (Finset α)}
    (hu : ∀ D ∈ T, D.card = 3) (hi : Intersecting T)

include hu hi in
example {A B C : Finset α} (a : A.card = 2) (b : B.card = 2) (c : C.card = 2)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C)
    (hit : ∀ D ∈ T, ¬ Disjoint A D ∧ ¬ Disjoint B D ∧ ¬ Disjoint C D) :
    T.card ≤ 4 := four_transversals hu hi a b c ab ac bc hit

include hu hi in
example (hf : ¬ HasFlower 4 T)
    (hd : ∀ x y, x ≠ y → (T.filter fun D => x ∈ D ∧ y ∈ D).card ≤ 2) :
    T.card ≤ 10 := by
  apply ten_of_codegree_two hu hi hf
  simpa only [through,filter_filter] using hd

#print axioms four_transversals
#print axioms ten_of_codegree_two
#print axioms through_le_ten
#print axioms codegree_eq_link

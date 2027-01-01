import ErdosSwarm

/-! Check the eight-point packing and the four-petal threshold. -/

open Finset ErdosSwarm.Erdos20 ErdosSwarm.Erdos20.Pack
open _root_.Erdos20 (f)

example {I α : Type} [Fintype I] [Fintype α] [DecidableEq α]
    (A : I → Finset α) (small : Fintype.card α ≤ 8) (size : ∀ i, (A i).card = 3)
    (pairs : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ A i ∧ y ∈ A i).card ≤ 3) :
    (∀ S, Flower A S → S.card < 4) ∧ (∀ S, Matching A S → S.card ≤ 2) :=
  triples_on_eight A small size pairs

example : Function.Injective eightTriples ∧ (∀ i, (eightTriples i).card = 3) ∧
    (∀ S, Flower eightTriples S → S.card < 4) ∧
    (∀ S, Matching eightTriples S → S.card ≤ 2) := eightTriples_spec

example : Pack 4 2 3 26 := twentySix
example : 36 < f 3 4 := thirty_six_lt_f_three_four

#print axioms triples_on_eight
#print axioms eightTriples_spec
#print axioms twentySix
#print axioms thirty_six_lt_f_three_four

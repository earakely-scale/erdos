import ErdosSwarm

/-! Root import checks for the rank-three threshold. -/

open ErdosSwarm.Erdos20

example {α : Type*} [DecidableEq α] {T : Finset (Finset α)}
    (h : Triples.Free T) : T.card ≤ 20 := h.card_le_twenty

example : _root_.Erdos20.f 3 3 = 21 := f_three_three_eq
example : _root_.Erdos20.f 4 3 ≤ 155 := f_four_three_le_155

#print axioms Triples.Free.card_le_twenty
#print axioms f_three_three_eq
#print axioms f_four_three_le_155

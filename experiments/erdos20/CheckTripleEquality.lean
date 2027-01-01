import ErdosSwarm

/-! Equality in the rank-three bound. -/

open ErdosSwarm.Erdos20.Triples

variable {α : Type*} [DecidableEq α] {T : Finset (Finset α)}
  (h : Free T) (ht : 20 ≤ T.card) {A : Finset α}

include h ht
example (x : α) : (through T x).card ≤ 5 := h.degree_five_twenty ht x
example (x : α) (U : Finset α) : ¬ Triangle T x U := h.no_triangle_twenty ht x U
example (ha : A ∈ T) (x : α) : (single T A x).card ≤ 2 := h.single_two_twenty ht ha x
example (ha : A ∈ T) : (touch T A).card = 10 := h.touch_ten ht ha

#print axioms ErdosSwarm.Erdos20.Triples.Free.degree_five_twenty
#print axioms ErdosSwarm.Erdos20.Triples.Free.no_triangle_twenty
#print axioms ErdosSwarm.Erdos20.Triples.Free.single_two_twenty
#print axioms ErdosSwarm.Erdos20.Triples.Free.touch_ten

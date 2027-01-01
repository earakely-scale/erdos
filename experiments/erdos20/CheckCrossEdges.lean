import ErdosSwarm

/-! Both improvements to seven and a sharp example. -/

open Finset ErdosSwarm.Erdos20.Triples

variable {α : Type} [DecidableEq α] {L R : Finset (Finset α)} (h : CrossEdges L R)

include h in
example (a : L.Nonempty) (b : R.Nonempty) : L.card + R.card ≤ 7 := h.seven a b

include h in
example (a : 2 ≤ L.card) (b : 2 ≤ R.card) : L.card + R.card ≤ 6 := h.six_of_two a b

include h in
example (a : L.Nonempty) (b : R.Nonempty)
    (l : ∀ A ∈ L, ∃ x ∈ A, (through R x).card ≤ 2)
    (r : ∀ B ∈ R, ∃ x ∈ B, (through L x).card ≤ 2) :
    L.card + R.card ≤ 6 := h.six_of_low a b l r

example : ∃ L R : Finset (Finset (Fin 5)), CrossEdges L R ∧ L.Nonempty ∧ R.Nonempty ∧
    L.card + R.card = 7 := by
  refine ⟨{{0,1}}, {{0,2},{0,3},{0,4},{1,2},{1,3},{1,4}}, ⟨?_,?_,?_,?_,?_⟩, ?_, ?_, ?_⟩
    <;> decide +kernel

#print axioms CrossEdges.seven
#print axioms CrossEdges.six_of_two
#print axioms CrossEdges.six_of_low

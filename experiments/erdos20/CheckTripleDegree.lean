import ErdosSwarm

/-! Check the degree and incidence bounds for triples. -/

open Finset ErdosSwarm.Erdos20.Pack

variable {I α : Type} [Fintype I] [DecidableEq α] {A : I → Finset α}
  (inj : Function.Injective A) (size : ∀ i, (A i).card = 3)
  (free : ∀ S, Flower A S → S.card < 4)

include inj size free

example (x : α) : (univ.filter fun i => x ∈ A i).card ≤ 10 :=
  triple_degree_le_ten inj size free x

example [Fintype α] : 3 * Fintype.card I ≤ 10 * Fintype.card α :=
  triple_incidence_bound inj size free

example [Fintype α] (small : Fintype.card α ≤ 8) : Fintype.card I ≤ 26 :=
  triples_le_twenty_six small inj size free

#print axioms triple_degree_le_ten
#print axioms triple_incidence_bound
#print axioms triples_le_twenty_six

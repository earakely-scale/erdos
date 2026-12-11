import FormalConjectures.ErdosProblems.«794»

/-!
# Erdős Problem 794: Harris's counterexample, at `n = 3`

FC asks whether every `3`-uniform hypergraph on `3n` vertices with at least `n³ + 1` edges
contains `4` vertices spanning `3` edges or `5` vertices spanning `7` edges. Harris's hypergraph
(FC `harrisHypergraph`, on `Fin 9`) has `28 = 3³ + 1` edges and neither configuration. FC already
proves this as `erdos_794.variants.harris` (by `decide +kernel`). Taking `n = 3` (`3 * 3 = 9`
definitionally) refutes the universal statement.

* `harris_card_ge`: `3 ^ 3 + 1 ≤ harrisHypergraph.card`.
* `erdos_794`: the FC statement, taken by `type_of%`.
-/

namespace ErdosSwarm.Erdos794

open _root_.Erdos794

/-- Harris's hypergraph has at least `3³ + 1 = 28` edges. -/
theorem harris_card_ge : 3 ^ 3 + 1 ≤ harrisHypergraph.card := by
  rw [erdos_794.variants.harris.2.1]; norm_num

/-- Erdős #794: Harris's hypergraph at `n = 3` is a counterexample. -/
theorem erdos_794 : type_of% @_root_.Erdos794.erdos_794 := by
  intro h
  obtain ⟨hu, -, h43, h57⟩ := erdos_794.variants.harris
  rcases h 3 harrisHypergraph hu harris_card_ge with h1 | h1
  exacts [h43 h1, h57 h1]

end ErdosSwarm.Erdos794

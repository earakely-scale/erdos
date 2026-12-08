import ErdosSwarm

/-!
# Check: Erdős #1033, `variants.three_halves`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos1033/three_halves/CheckThreeHalves.lean`
-/

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos1033.erdos_1033.variants.three_halves :=
  ErdosSwarm.Results.erdos_1033_variants_three_halves

-- The same statement, written out token for token as in FC 1033.lean.
section Literal

open Filter Finset

namespace Erdos1033

example :
    ¬ ∀ n : ℕ, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], n ^ 2 < 4 * #G.edgeFinset →
      ∃ t, G.IsNClique 3 t ∧ 3 * n ≤ 2 * ∑ v ∈ t, G.degree v :=
  ErdosSwarm.Results.erdos_1033_variants_three_halves

end Erdos1033

end Literal

section Witness

open Finset ErdosSwarm.Erdos1033

-- `A = {0, …, 13}` has degree `10`, `B = {14, …, 22}` has degree `14`, and there are `133` edges.
example : threeHalvesGraph.degree 0 = 10 ∧ threeHalvesGraph.degree 13 = 10 := by
  simp [degree_threeHalvesGraph]
example : threeHalvesGraph.degree 14 = 14 ∧ threeHalvesGraph.degree 22 = 14 := by
  simp [degree_threeHalvesGraph]
example : #threeHalvesGraph.edgeFinset = 133 := card_edgeFinset_threeHalvesGraph
example : 23 ^ 2 < 4 * #threeHalvesGraph.edgeFinset := by
  rw [card_edgeFinset_threeHalvesGraph]; norm_num

-- Matched pairs of `A` are adjacent, other pairs inside `A` and pairs inside `B` are not.
example : threeHalvesGraph.Adj 0 1 ∧ threeHalvesGraph.Adj 12 13 := by decide
example : ¬ threeHalvesGraph.Adj 1 2 ∧ ¬ threeHalvesGraph.Adj 14 15 := by decide
example : threeHalvesGraph.Adj 0 14 ∧ threeHalvesGraph.Adj 13 22 := by decide

-- The triangle `{0, 1, 14}` has degree sum `34`, and `2 · 34 = 68 < 69 = 3 · 23`.
example : threeHalvesGraph.IsNClique 3 {0, 1, 14} := by
  rw [SimpleGraph.is3Clique_triple_iff]; decide
example : ∑ v ∈ ({0, 1, 14} : Finset (Fin 23)), threeHalvesGraph.degree v = 34 := by
  rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp [degree_threeHalvesGraph]
example (t : Finset (Fin 23)) (ht : threeHalvesGraph.IsNClique 3 t) :
    2 * ∑ v ∈ t, threeHalvesGraph.degree v < 3 * 23 :=
  two_mul_sum_degree_lt_of_isNClique ht

end Witness

#print axioms ErdosSwarm.Results.erdos_1033_variants_three_halves

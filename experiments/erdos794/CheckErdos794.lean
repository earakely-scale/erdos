import ErdosSwarm

/-! # Checking Erdős Problem 794 (Harris's counterexample at `n = 3`) -/

open Filter

namespace Erdos794

/-- The FC statement (FC 794.lean:59-61), restated token for token, proved by the module
theorem. -/
example :
    ¬ ∀ n : ℕ, ∀ H : Finset (Finset (Fin (3 * n))), H.IsUniform 3 →
      n ^ 3 + 1 ≤ H.card → H.ContainsSubgraph 4 3 ∨ H.ContainsSubgraph 5 7 :=
  ErdosSwarm.Erdos794.erdos_794

/-- The same literal statement, proved by the Results export. -/
example :
    ¬ ∀ n : ℕ, ∀ H : Finset (Finset (Fin (3 * n))), H.IsUniform 3 →
      n ^ 3 + 1 ≤ H.card → H.ContainsSubgraph 4 3 ∨ H.ContainsSubgraph 5 7 :=
  ErdosSwarm.Results.erdos_794

/-- Both exports have the FC type. -/
example : type_of% @_root_.Erdos794.erdos_794 := ErdosSwarm.Erdos794.erdos_794
example : type_of% @_root_.Erdos794.erdos_794 := ErdosSwarm.Results.erdos_794

/- ## The witness at `n = 3` -/

/-- `Fin (3 * 3)` is `Fin 9` definitionally, so Harris's hypergraph is a valid `H` at `n = 3`. -/
example : Finset (Finset (Fin (3 * 3))) = Finset (Finset (Fin 9)) := rfl

/-- Harris's hypergraph has exactly `28 = 3³ + 1` edges, so the edge bound is met with equality. -/
example : harrisHypergraph.card = 3 ^ 3 + 1 := by
  rw [erdos_794.variants.harris.2.1]; norm_num

example : 3 ^ 3 + 1 ≤ harrisHypergraph.card := ErdosSwarm.Erdos794.harris_card_ge

/-- Without the extra edge `{0, 1, 2}`, the `27` transversal triples fall one short of `3³ + 1`. -/
example : (harrisHypergraph.erase {0, 1, 2}).card = 27 ∧
    ¬ 3 ^ 3 + 1 ≤ (harrisHypergraph.erase {0, 1, 2}).card := by
  decide +kernel

/-- The configurations are not vacuous: `{0, 1, 3, 6}` spans `2` edges of Harris's hypergraph
(`{0, 3, 6}` and `{1, 3, 6}`), so it contains `4` vertices spanning `2` edges. -/
example : harrisHypergraph.ContainsSubgraph 4 2 := by
  refine ⟨{0, 1, 3, 6}, by decide, ?_⟩
  decide +kernel

/-- Adding the edge `{0, 1, 3}` creates `4` vertices spanning `3` edges (on `{0, 1, 3, 6}`), so
Harris's hypergraph is edge-maximal for the `(4, 3)` configuration on this vertex set. -/
example : (insert {0, 1, 3} harrisHypergraph).ContainsSubgraph 4 3 := by
  refine ⟨{0, 1, 3, 6}, by decide, ?_⟩
  decide +kernel

/-- Balogh's remark (FC `variants.balogh`): a `(5, 7)` configuration contains a `(4, 3)` one, so
for Harris's hypergraph the second negation follows from the first. -/
example : ¬ harrisHypergraph.ContainsSubgraph 5 7 := fun h =>
  erdos_794.variants.harris.2.2.1
    (erdos_794.variants.balogh _ erdos_794.variants.harris.1 h)

/- ## Why `n = 3`: the small cases hold vacuously -/

/-- At `n = 0` there is no vertex, so a `3`-uniform `H` has no edge (`{∅}` is not `3`-uniform),
and `0 ^ 3 + 1 ≤ H.card` fails. -/
example (H : Finset (Finset (Fin (3 * 0)))) (hH : H.IsUniform 3) : ¬ 0 ^ 3 + 1 ≤ H.card := by
  have hsub : H ⊆ Finset.powersetCard 3 Finset.univ := fun e he =>
    Finset.mem_powersetCard.2 ⟨Finset.subset_univ e, hH e he⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at this
  simp at this ⊢
  omega

/-- The uniformity hypothesis matters at `n = 0`: `{∅}` has `1 = 0 ^ 3 + 1` edges. -/
example : 0 ^ 3 + 1 ≤ ({∅} : Finset (Finset (Fin (3 * 0)))).card ∧
    ¬ ({∅} : Finset (Finset (Fin (3 * 0)))).IsUniform 3 := by
  refine ⟨by simp, fun h => ?_⟩
  have := h ∅ (Finset.mem_singleton_self _)
  simp at this

/-- At `n = 1` a `3`-uniform hypergraph on `Fin 3` has at most one edge, below `1 ^ 3 + 1`. -/
example (H : Finset (Finset (Fin (3 * 1)))) (hH : H.IsUniform 3) : ¬ 1 ^ 3 + 1 ≤ H.card := by
  have hsub : H ⊆ Finset.powersetCard 3 Finset.univ := fun e he =>
    Finset.mem_powersetCard.2 ⟨Finset.subset_univ e, hH e he⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at this
  simp at this ⊢
  omega

end Erdos794

/- ## Axioms -/

/--
info: 'ErdosSwarm.Erdos794.erdos_794' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos794.erdos_794

/--
info: 'ErdosSwarm.Results.erdos_794' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_794

/--
info: 'ErdosSwarm.Erdos794.harris_card_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos794.harris_card_ge

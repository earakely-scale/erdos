import ErdosSwarm

/-! # Checking the Frankl–Füredi seed for Erdős Problem 794

`ErdosSwarm.Erdos794FranklFuredi` proves that the balanced blow-up of the `2-(6,3,2)` design
`ff6` is a `K₄⁻`-free `3`-graph on `6 m` vertices with at least `10 m³` edges (density `5/18`).
This fixture restates the four module theorems, derives the `m = 2` case (`80` edges on
`Fin 12`) and pins the axioms. -/

namespace ErdosSwarm.Erdos794

/-- The design, restated token for token. -/
example : ff6 =
    {{0,1,2},{0,1,3},{0,2,4},{0,3,5},{0,4,5},{1,2,5},{1,3,4},{1,4,5},{2,3,4},{2,3,5}} := rfl

/- ## The four module theorems, restated -/

example : ff6.IsUniform 3 := ff6_isUniform

example : ff6.card = 10 := ff6_card

example : ¬ ff6.ContainsSubgraph 4 3 := not_ff6_containsSubgraph

example (m : ℕ) : ∃ H : Finset (Finset (Fin (6 * m))), H.IsUniform 3 ∧
    ¬ H.ContainsSubgraph 4 3 ∧ 10 * m ^ 3 ≤ H.card := exists_blowup m

/- ## The design property and the instance `m = 2` -/

/-- Every `4`-subset of `Fin 6` contains exactly two triples of `ff6` (a `2-(6,3,2)` design), so
`ff6` does contain `4` vertices spanning `2` edges: the bound `3` is sharp. -/
example : ∀ S ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin 6)),
    (ff6.filter (· ⊆ S)).card = 2 := by
  decide +kernel

example : ff6.ContainsSubgraph 4 2 := by
  refine ⟨{0, 1, 2, 3}, by decide, ?_⟩
  unfold ff6; decide +kernel

/-- The case `m = 2`: a `K₄⁻`-free `3`-graph on `Fin 12` with at least `80 = 10 · 2³` edges. -/
example : ∃ H : Finset (Finset (Fin 12)), H.IsUniform 3 ∧ ¬ H.ContainsSubgraph 4 3 ∧
    80 ≤ H.card := by
  obtain ⟨H, h1, h2, h3⟩ := exists_blowup 2
  exact ⟨H, h1, h2, by norm_num at h3; exact h3⟩

/-- At `m = 1` the blow-up along the identity is `ff6` itself. -/
example : blowup (id : Fin 6 → Fin 6) = ff6 := by
  decide +kernel

end ErdosSwarm.Erdos794

/- ## Axioms -/

/--
info: 'ErdosSwarm.Erdos794.exists_blowup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos794.exists_blowup

/--
info: 'ErdosSwarm.Erdos794.not_blowup_containsSubgraph' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Erdos794.not_blowup_containsSubgraph

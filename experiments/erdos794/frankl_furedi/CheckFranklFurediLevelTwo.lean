import ErdosSwarm

/-! # Checking level two of the Frankl–Füredi construction for Erdős Problem 794

`ErdosSwarm.Erdos794FranklFurediLevelTwo` adds, inside each part of the blow-up `blowup π` of
`ff6`, the blow-up along a second map `σ`, and shows that the union `blowupTwo π σ` is still a
`K₄⁻`-free `3`-graph whose edge count is the sum of the two families. This fixture restates
`blowupTwo` by `rfl` and the four module theorems, derives the balanced case on
`Fin 6 × Fin 6` (`π = Prod.fst`, `σ = Prod.snd`), and pins the axioms. -/

namespace ErdosSwarm.Erdos794

open Finset

/-- The definition, restated token for token. -/
example {V : Type*} [Fintype V] [DecidableEq V] (π σ : V → Fin 6) :
    blowupTwo π σ = blowup π ∪ (blowup σ).filter (fun e => ∀ x ∈ e, ∀ y ∈ e, π x = π y) :=
  rfl

/- ## The four module theorems, restated -/

example {V : Type*} [Fintype V] [DecidableEq V] (π : V → Fin 6) {H : Finset (Finset V)}
    (hH : H.IsUniform 3) (hH4 : ¬ H.ContainsSubgraph 4 3)
    (hπ : ∀ e ∈ H, ∀ x ∈ e, ∀ y ∈ e, π x = π y) : ¬ (blowup π ∪ H).ContainsSubgraph 4 3 :=
  not_blowup_union_containsSubgraph π hH hH4 hπ

example {V : Type*} [Fintype V] [DecidableEq V] (π σ : V → Fin 6) :
    (blowupTwo π σ).IsUniform 3 :=
  blowupTwo_isUniform π σ

example {V : Type*} [Fintype V] [DecidableEq V] (π σ : V → Fin 6) :
    ¬ (blowupTwo π σ).ContainsSubgraph 4 3 :=
  not_blowupTwo_containsSubgraph π σ

example {V : Type*} [Fintype V] [DecidableEq V] (π σ : V → Fin 6) :
    (blowupTwo π σ).card =
      (blowup π).card + ((blowup σ).filter (fun e => ∀ x ∈ e, ∀ y ∈ e, π x = π y)).card :=
  card_blowupTwo π σ

/- ## The balanced level two on `Fin 6 × Fin 6` -/

/-- The balanced level-two hypergraph on `36` vertices is `K₄⁻`-free. -/
example : ¬ (blowupTwo (Prod.fst : Fin 6 × Fin 6 → Fin 6) Prod.snd).ContainsSubgraph 4 3 :=
  not_blowupTwo_containsSubgraph Prod.fst Prod.snd

/-- It is `3`-uniform, and its edge count splits as outer plus inner edges. -/
example : (blowupTwo (Prod.fst : Fin 6 × Fin 6 → Fin 6) Prod.snd).IsUniform 3 ∧
    (blowupTwo (Prod.fst : Fin 6 × Fin 6 → Fin 6) Prod.snd).card =
      (blowup (Prod.fst : Fin 6 × Fin 6 → Fin 6)).card +
        ((blowup (Prod.snd : Fin 6 × Fin 6 → Fin 6)).filter
          (fun e => ∀ x ∈ e, ∀ y ∈ e, x.1 = y.1)).card :=
  ⟨blowupTwo_isUniform _ _, card_blowupTwo _ _⟩

end ErdosSwarm.Erdos794

/- ## Axioms -/

/--
info: 'ErdosSwarm.Erdos794.not_blowupTwo_containsSubgraph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos794.not_blowupTwo_containsSubgraph

/--
info: 'ErdosSwarm.Erdos794.card_blowupTwo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos794.card_blowupTwo

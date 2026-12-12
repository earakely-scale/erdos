import ErdosSwarm

/-!
# Fixture for Erdős #834 `parts.ii`

This file imports only the root (`import ErdosSwarm`). It checks that the Results entry has
exactly FC's type and that the literal FC statement follows from both exports. It also checks
the witness: `H` on `Fin 9` has `22` edges, the degree of vertex `3` is `10` and every other
degree is `7`, the masks in `W` cover every edge exactly once, `H` is neither `1`- nor
`2`-colourable, and `col3` is a weak proper `3`-colouring.
-/

/-- The Results entry. -/
example : type_of% @_root_.Erdos834.erdos_834.parts.ii :=
  ErdosSwarm.Results.erdos_834_parts_ii

-- The literal FC statement (FC 834.lean:60-66, `namespace Erdos834`, `open Filter Asymptotics`).

namespace Erdos834

open Filter Asymptotics

theorem check_parts_ii :
    ∃ (n : ℕ) (H : Finset (Finset (Fin n))),
    H.IsUniform 3 ∧ H.HasHypergraphChromaticNumber 3 ∧
      (∀ e ∈ H, (H.erase e).HypergraphColorable 2) ∧
      (∀ v : Fin n, (H.filter (fun e ↦ v ∉ e)).HypergraphColorable 2) ∧
      ∀ v : Fin n, 7 ≤ H.hypergraphDegree v := by
  exact ErdosSwarm.Erdos834.parts_ii

theorem check_parts_ii' :
    ∃ (n : ℕ) (H : Finset (Finset (Fin n))),
    H.IsUniform 3 ∧ H.HasHypergraphChromaticNumber 3 ∧
      (∀ e ∈ H, (H.erase e).HypergraphColorable 2) ∧
      (∀ v : Fin n, (H.filter (fun e ↦ v ∉ e)).HypergraphColorable 2) ∧
      ∀ v : Fin n, 7 ≤ H.hypergraphDegree v := by
  exact ErdosSwarm.Results.erdos_834_parts_ii

end Erdos834

open ErdosSwarm.Erdos834

/-- The witness has `22` edges. -/
example : H.card = 22 := by decide +kernel

/-- The degrees are `7, 7, 7, 10, 7, 7, 7, 7, 7`. -/
example : (List.finRange 9).map H.hypergraphDegree = [7, 7, 7, 10, 7, 7, 7, 7, 7] := by
  unfold Finset.hypergraphDegree
  decide +kernel

/-- `W` lists `22` distinct triples, each increasing. -/
example : E.length = 22 ∧ E.Nodup ∧ E.all (fun t => t.1 < t.2.1 && t.2.1 < t.2.2) = true := by
  decide +kernel

/-- Each mask's colouring makes its own triple monochromatic. -/
example : W.all (fun p => monoB (maskCol p.2) p.1) = true := by decide +kernel

example : ¬ H.HypergraphColorable 2 := not_colorable_two

example : ¬ H.HypergraphColorable 1 := not_colorable_one

example : H.IsProperHypergraphColoring col3 := by
  unfold Finset.IsProperHypergraphColoring
  decide +kernel

/-- info: 'ErdosSwarm.Erdos834.all_mono' depends on axioms: [propext] -/
#guard_msgs in #print axioms ErdosSwarm.Erdos834.all_mono

/-- info: 'ErdosSwarm.Erdos834.erase_colorable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Erdos834.erase_colorable

/-- info: 'ErdosSwarm.Erdos834.parts_ii' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Erdos834.parts_ii

/-- info: 'ErdosSwarm.Results.erdos_834_parts_ii' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Results.erdos_834_parts_ii

import ErdosSwarm

/-!
# Check: Erdős #712, `Erdos712.erdos_712.variants.graph_case` and `graph_case_div_sq`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos712/CheckGraphCase.lean`
-/

-- The FC statements, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos712.erdos_712.variants.graph_case :=
  @ErdosSwarm.Results.erdos_712_variants_graph_case

example : type_of% @_root_.Erdos712.erdos_712.variants.graph_case_div_sq :=
  @ErdosSwarm.Results.erdos_712_variants_graph_case_div_sq

-- The same statements, written out token for token as in FC 712.lean:65-75.
section Literal

open Erdos712
open Filter Asymptotics
open scoped Topology

example (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ ↦ (Hypergraph.cliqueExtremalNumber n 2 k : ℝ) / n.choose 2)
      atTop (𝓝 (1 - 1 / ((k : ℝ) - 1))) :=
  ErdosSwarm.Results.erdos_712_variants_graph_case k hk

example (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ ↦ (Hypergraph.cliqueExtremalNumber n 2 k : ℝ) / (n : ℝ) ^ 2)
      atTop (𝓝 ((1 / 2) * (1 - 1 / ((k : ℝ) - 1)))) :=
  ErdosSwarm.Results.erdos_712_variants_graph_case_div_sq k hk

-- Triangles: the limit is 1/2.
example : Tendsto (fun n : ℕ ↦ (Hypergraph.cliqueExtremalNumber n 2 3 : ℝ) / n.choose 2)
    atTop (𝓝 (1 / 2)) := by
  have := ErdosSwarm.Erdos712.graph_case 3 (by norm_num)
  norm_num at this
  exact this

end Literal

open Finset SimpleGraph ErdosSwarm.Erdos712

-- Exact values from Turán's theorem and Mathlib's closed form for `#E(T(n, r))`.
-- T(4, 2) = K_{2,2}: 4 edges.
example : Hypergraph.cliqueExtremalNumber 4 2 3 = 4 := by
  rw [cliqueExtremalNumber_two_eq 4 3 (by norm_num), card_edgeFinset_turanGraph]; decide

-- T(5, 2) = K_{3,2}: 6 edges.
example : Hypergraph.cliqueExtremalNumber 5 2 3 = 6 := by
  rw [cliqueExtremalNumber_two_eq 5 3 (by norm_num), card_edgeFinset_turanGraph]; decide

-- T(6, 2) = K_{3,3}: 9 edges.
example : Hypergraph.cliqueExtremalNumber 6 2 3 = 9 := by
  rw [cliqueExtremalNumber_two_eq 6 3 (by norm_num), card_edgeFinset_turanGraph]; decide

-- T(4, 3) = K_{2,1,1}: 5 edges.
example : Hypergraph.cliqueExtremalNumber 4 2 4 = 5 := by
  rw [cliqueExtremalNumber_two_eq 4 4 (by norm_num), card_edgeFinset_turanGraph]; decide

-- T(7, 3) = K_{3,2,2}: 16 edges.
example : Hypergraph.cliqueExtremalNumber 7 2 4 = 16 := by
  rw [cliqueExtremalNumber_two_eq 7 4 (by norm_num), card_edgeFinset_turanGraph]; decide

-- k = 2: no edge is allowed, matching the limit 1 - 1/1 = 0.
example (n : ℕ) : Hypergraph.cliqueExtremalNumber n 2 2 = 0 := by
  rw [cliqueExtremalNumber_two_eq n 2 le_rfl, card_edgeFinset_turanGraph]; simp [Nat.mod_one]

/-- info: 'ErdosSwarm.Erdos712.cliqueExtremalNumber_two_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos712.cliqueExtremalNumber_two_eq

/-- info: 'ErdosSwarm.Erdos712.graph_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos712.graph_case

/-- info: 'ErdosSwarm.Erdos712.graph_case_div_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos712.graph_case_div_sq

/-- info: 'ErdosSwarm.Results.erdos_712_variants_graph_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_712_variants_graph_case

/-- info: 'ErdosSwarm.Results.erdos_712_variants_graph_case_div_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_712_variants_graph_case_div_sq

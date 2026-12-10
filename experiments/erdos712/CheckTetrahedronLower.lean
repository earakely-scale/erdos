import ErdosSwarm

/-!
# Check: Erdős #712, the tetrahedron-free triple density is at least `5/9`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos712/CheckTetrahedronLower.lean`
-/

open Filter Topology

-- The finite bound for every `n`.
example (n : ℕ) : 5 * n.choose 3 ≤ 9 * Hypergraph.cliqueExtremalNumber n 3 4 :=
  ErdosSwarm.Erdos712.five_mul_choose_three_le_cliqueExtremalNumber n

-- The limit exists and lies in `[5/9, 2/3]`.
example :
    ∃ π ∈ Set.Icc (5 / 9 : ℝ) (2 / 3),
      Filter.Tendsto (fun n : ℕ ↦ (Hypergraph.cliqueExtremalNumber n 3 4 : ℝ) / n.choose 3)
        Filter.atTop (𝓝 π) :=
  ErdosSwarm.Erdos712.limit_three_four_mem_Icc

-- n = 0: C(0, 3) = 0, so the bound holds with left side `0`.
example : 5 * (0 : ℕ).choose 3 ≤ 9 * Hypergraph.cliqueExtremalNumber 0 3 4 :=
  ErdosSwarm.Erdos712.five_mul_choose_three_le_cliqueExtremalNumber 0

-- n = 4: 5 · C(4, 3) = 20 ≤ 9 · ex(4), so ex(4) ≥ 3.
example : 3 ≤ Hypergraph.cliqueExtremalNumber 4 3 4 := by
  have h := ErdosSwarm.Erdos712.five_mul_choose_three_le_cliqueExtremalNumber 4
  have h4 : (4 : ℕ).choose 3 = 4 := by decide
  omega

-- n = 7: 5 · C(7, 3) = 175 ≤ 9 · ex(7), so ex(7) ≥ 20.
example : 20 ≤ Hypergraph.cliqueExtremalNumber 7 3 4 := by
  have h := ErdosSwarm.Erdos712.five_mul_choose_three_le_cliqueExtremalNumber 7
  have h7 : (7 : ℕ).choose 3 = 35 := by decide
  omega

/--
info: 'ErdosSwarm.Erdos712.five_mul_choose_three_le_cliqueExtremalNumber' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos712.five_mul_choose_three_le_cliqueExtremalNumber

/-- info: 'ErdosSwarm.Erdos712.limit_three_four_mem_Icc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos712.limit_three_four_mem_Icc

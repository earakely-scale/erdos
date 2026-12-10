import ErdosSwarm

/-!
# Check: Erdős #712, the tetrahedron-free triple density has a limit at most `2/3`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos712/CheckTetrahedronLimit.lean`
-/

open Filter Topology

-- The limit: `ex_3(n, K_4^3) / C(n, 3)` tends to some `π ∈ [0, 2/3]`.
example : ∃ π ∈ Set.Icc (0 : ℝ) (2 / 3),
    Filter.Tendsto (fun n : ℕ ↦ (Hypergraph.cliqueExtremalNumber n 3 4 : ℝ) / n.choose 3)
      Filter.atTop (𝓝 π) :=
  ErdosSwarm.Erdos712.limit_three_four_le_two_thirds

-- The pointwise ratio bound for every `n ≥ 3`.
example (n : ℕ) (hn : 3 ≤ n) :
    (Hypergraph.cliqueExtremalNumber n 3 4 : ℝ) / n.choose 3 ≤
      (2 * (n : ℝ) - 3) / (3 * ((n : ℝ) - 2)) :=
  ErdosSwarm.Erdos712.ratio_three_four_le hn

-- n = 4: C(4, 3) = 4 and (2·4 - 3) / (3·(4 - 2)) = 5/6.
example : (Hypergraph.cliqueExtremalNumber 4 3 4 : ℝ) / (4 : ℕ).choose 3 ≤ 5 / 6 := by
  have h := ErdosSwarm.Erdos712.ratio_three_four_le (n := 4) (by norm_num)
  norm_num at h
  exact h

-- n = 5: C(5, 3) = 10 and (2·5 - 3) / (3·(5 - 2)) = 7/9.
example : (Hypergraph.cliqueExtremalNumber 5 3 4 : ℝ) / (5 : ℕ).choose 3 ≤ 7 / 9 := by
  have h := ErdosSwarm.Erdos712.ratio_three_four_le (n := 5) (by norm_num)
  norm_num at h
  exact h

-- The deduction alone, from the finite bound as a hypothesis.
example (h : ∀ n : ℕ, Hypergraph.cliqueExtremalNumber n 3 4 * 9 ≤ n.choose 2 * (2 * n - 3)) :
    ∃ π ∈ Set.Icc (0 : ℝ) (2 / 3),
      Filter.Tendsto (fun n : ℕ ↦ (Hypergraph.cliqueExtremalNumber n 3 4 : ℝ) / n.choose 3)
        Filter.atTop (𝓝 π) :=
  ErdosSwarm.Erdos712.limit_three_four_le_of_mul_nine_le h

/-- info: 'ErdosSwarm.Erdos712.limit_three_four_le_two_thirds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos712.limit_three_four_le_two_thirds

/-- info: 'ErdosSwarm.Erdos712.ratio_three_four_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos712.ratio_three_four_le

/-- info: 'ErdosSwarm.Erdos712.limit_three_four_le_of_mul_nine_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos712.limit_three_four_le_of_mul_nine_le

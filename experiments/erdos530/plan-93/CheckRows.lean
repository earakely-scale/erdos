import ErdosSwarm

/-!
# Checks for the numerical rows C0, G2′ and W0′ of the 93/100 plan (Erdős #530)

The three statements are restated verbatim from `Plan.lean`: C0 and G2′ from `Rows.lean`,
and W0′ from `WidthRow.lean`. The last examples evaluate
the constants they use: `δ = 29243/216000`, `L₁ = 27·2^43`, `L = 9·2^26` and
`W(0) = 240 K₀`.
-/

open ErdosSwarm.Erdos530Gap93

example :
    firstError < xi ^ 2 ∧ (firstLevel : ℝ) ^ 2 ≤ 2 * 2 ^ 166 ∧ 43 / 50 ≤ kappa - firstFrac :=
  first_error

example :
    2 + xi ^ 2 < groupT (43 / 50) 1 ∧
      ∀ b ∈ Set.Icc (5 / 6 : ℝ) 1, 2 + xi ^ 2 < groupT (1 - (delta : ℝ) * b) b :=
  group_exclusion

example :
    capA * (1 + 8 * 1024 * (lastLevel : ℝ) ^ 3) / 2 ^ 166 ≤ eta ^ 2 / 4 ∧
    errU0 + errU1 + errU2 < xi ^ 2 ∧
    W 0 * (errU0 / Real.sqrt (6 / 5) + errU1 + errU2 * maxRadius) < 2 * (1 - rho) * eta ∧
    q + eta ≤ kappa - finalFrac ∧ 128 * maxRadius ≤ 2 ^ 166 ∧
    1024 * (lastLevel : ℝ) ^ 2 ≤ capA * 2 ^ 166 ∧ 1 + rho + xi < capC :=
  width_row

-- The second exclusion at both endpoints `b = 5/6` and `b = 1`.
example : 2 + xi ^ 2 < groupT (1 - (delta : ℝ) * (5 / 6)) (5 / 6) ∧
    2 + xi ^ 2 < groupT (1 - (delta : ℝ) * 1) 1 :=
  ⟨group_exclusion.2 _ ⟨le_rfl, by norm_num⟩, group_exclusion.2 _ ⟨by norm_num, le_rfl⟩⟩

example : (delta : ℝ) = 29243 / 216000 ∧ firstLevel = 27 * 2 ^ 43 ∧ lastLevel = 9 * 2 ^ 26 :=
  ⟨rfl, rfl, rfl⟩

-- `W(0) = 240 K₀ ≈ 68.638`, the weight of the tight grid row.
example : 68 < W 0 ∧ W 0 < 69 := by
  simp [W, K, broad, tents]
  norm_num

/--
info: 'ErdosSwarm.Erdos530Gap93.first_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms first_error

/--
info: 'ErdosSwarm.Erdos530Gap93.group_exclusion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms group_exclusion

/--
info: 'ErdosSwarm.Erdos530Gap93.width_row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms width_row

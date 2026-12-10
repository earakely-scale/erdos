import ErdosSwarm

/-! The seven numerical inequalities for the 93/100 width estimate, as exported by the root. -/

open ErdosSwarm.Erdos530Gap93

example :
    capA * (1 + 8 * 1024 * (lastLevel : ℝ) ^ 3) / 2 ^ 166 ≤ eta ^ 2 / 4 ∧
    errU0 + errU1 + errU2 < xi ^ 2 ∧
    W 0 * (errU0 / Real.sqrt (6 / 5) + errU1 + errU2 * maxRadius) < 2 * (1 - rho) * eta ∧
    q + eta ≤ kappa - finalFrac ∧ 128 * maxRadius ≤ 2 ^ 166 ∧
    1024 * (lastLevel : ℝ) ^ 2 ≤ capA * 2 ^ 166 ∧ 1 + rho + xi < capC := width_row

/-- info: 'ErdosSwarm.Erdos530Gap93.width_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos530Gap93.width_row

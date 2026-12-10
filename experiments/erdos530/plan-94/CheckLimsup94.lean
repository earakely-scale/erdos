import ErdosSwarm

/-! Check the statements and axioms of the `24 / 25` and `47 / 50` limsup bounds
for Erdős #530 through the library root. -/

open Filter ErdosSwarm.Erdos530Limsup

example : limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 24 / 25 :=
  limsup_ell_div_sqrt_le_24_25

example : limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 47 / 50 :=
  limsup_ell_div_sqrt_le_47_50

/-- info: 'ErdosSwarm.Erdos530Limsup.limsup_ell_div_sqrt_le_24_25' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos530Limsup.limsup_ell_div_sqrt_le_24_25

/-- info: 'ErdosSwarm.Erdos530Limsup.limsup_ell_div_sqrt_le_47_50' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos530Limsup.limsup_ell_div_sqrt_le_47_50

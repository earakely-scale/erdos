import ErdosSwarm

/-! Check the statement and axioms of the `93 / 100` limsup bound for Erdős #530. -/

open Filter

example : limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 93 / 100 :=
  ErdosSwarm.Erdos530Limsup.limsup_ell_div_sqrt_le_93_100

/-- info: 'ErdosSwarm.Erdos530Limsup.limsup_ell_div_sqrt_le_93_100' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Erdos530Limsup.limsup_ell_div_sqrt_le_93_100

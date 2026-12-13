import ErdosSwarm

/-! The unconditional edge rows, finite Sidon bound and strict limsup bound for Erdős #530. -/

open ErdosSwarm.Erdos530Gap9295 Filter

example : EdgeRows := Final9295.edge_rows

example : ∀ N : ℕ, 2 ^ 480 ≤ N →
    (Erdos530FC.ell N : ℝ) < (929495 / 1000000) * Real.sqrt N :=
  Final9295.visible_gap_9295

example : limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop <
    9295 / 10000 := Final9295.limsup_lt

/-- info: 'ErdosSwarm.Erdos530Gap9295.Final9295.limsup_lt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Final9295.limsup_lt

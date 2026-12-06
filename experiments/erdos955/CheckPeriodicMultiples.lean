import ErdosSwarm

/-! Root-import checks for the four sets of multiples modulo 420. -/

example : ((Finset.range 420).filter (fun n => 6 ∣ n ∨ 20 ∣ n ∨ 28 ∣ n ∨ 70 ∣ n)).card = 94 := by
  decide +kernel

example : {n : ℕ | 6 ∣ n ∨ 20 ∣ n ∨ 28 ∣ n ∨ 70 ∣ n}.HasDensity (47 / 210 : ℝ) :=
  ErdosSwarm.Erdos955.hasDensity_multiples_6_20_28_70

#print axioms ErdosSwarm.Erdos955.hasDensity_multiples_6_20_28_70

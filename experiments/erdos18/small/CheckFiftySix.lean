import ErdosSwarm

/-! Check the upstream value of `practicalH` and its lower-bound witness. -/

open Erdos18

example : practicalH 56 = 5 := ErdosSwarm.Results.erdos_18_practicalH_fiftysix

example (B : Finset ℕ) (hB : B ⊆ Nat.divisors 56) (hcard : B.card = 4) : (∑ d ∈ B, d) ≠ 55 := by
  intro hsum
  have := ErdosSwarm.Erdos18.five_le_card hB hsum
  omega

/-- info: 'ErdosSwarm.Erdos18.five_le_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos18.five_le_card

/-- info: 'ErdosSwarm.Erdos18.practicalH_fiftysix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos18.practicalH_fiftysix

/-- info: 'ErdosSwarm.Results.erdos_18_practicalH_fiftysix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_18_practicalH_fiftysix

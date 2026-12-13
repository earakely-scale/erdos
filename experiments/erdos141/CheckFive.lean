import ErdosSwarm

/-! # The length-five witness for Erdős Problem 141 and its axiom dependencies -/

open Erdos141 ErdosSwarm.Erdos141Five

example :
    ({9843019, 9843049, 9843079, 9843109, 9843139} : Set ℕ).IsAPAndPrimeProgressionOfLength 5 :=
  five_consecutive

example : ∃ s : Set ℕ, s.IsAPAndPrimeProgressionOfLength 5 := exists_five

/--
info: 'ErdosSwarm.Erdos141Five.five_consecutive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos141Five.five_consecutive

/--
info: 'ErdosSwarm.Erdos141Five.exists_five' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos141Five.exists_five

import ErdosSwarm

/-! # The length-seven witness for Erdős Problem 141 and its axiom dependencies -/

open Erdos141 ErdosSwarm.Erdos141Seven

example :
    ({8712504158095956944588460579895099454926532901296829581641081, 8712504158095956944588460579895099454926532901296829581641291, 8712504158095956944588460579895099454926532901296829581641501, 8712504158095956944588460579895099454926532901296829581641711, 8712504158095956944588460579895099454926532901296829581641921, 8712504158095956944588460579895099454926532901296829581642131, 8712504158095956944588460579895099454926532901296829581642341} : Set ℕ).IsAPAndPrimeProgressionOfLength
      7 :=
  seven_consecutive

example : ∃ s : Set ℕ, s.IsAPAndPrimeProgressionOfLength 7 := exists_seven

/-- With the accepted length-five and length-six witnesses, every length from five to seven
occurs. -/
example : ∀ k, 5 ≤ k → k ≤ 7 → ∃ s : Set ℕ, s.IsAPAndPrimeProgressionOfLength k := by
  intro k h5 h7
  obtain rfl | rfl | rfl : k = 5 ∨ k = 6 ∨ k = 7 := by omega
  · exact ErdosSwarm.Erdos141Five.exists_five
  · exact ErdosSwarm.Erdos141Six.exists_six
  · exact exists_seven

/-- With FC's length-three theorem and the accepted lengths four to six, every length from
three to seven occurs. -/
example : ∀ k, 3 ≤ k → k ≤ 7 → ∃ s : Set ℕ, s.IsAPAndPrimeProgressionOfLength k := by
  intro k h3 h7
  obtain rfl | rfl | rfl | rfl | rfl : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  · exact exists_three_consecutive_primes_in_ap
  · exact ErdosSwarm.Erdos141Four.exists_four
  · exact ErdosSwarm.Erdos141Five.exists_five
  · exact ErdosSwarm.Erdos141Six.exists_six
  · exact exists_seven

/--
info: 'ErdosSwarm.Erdos141Seven.seven_consecutive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos141Seven.seven_consecutive

/--
info: 'ErdosSwarm.Erdos141Seven.exists_seven' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos141Seven.exists_seven

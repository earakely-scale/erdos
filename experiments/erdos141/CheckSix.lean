import ErdosSwarm

/-! # The length-six witness for Erdős Problem 141 and its axiom dependencies -/

open Erdos141 ErdosSwarm.Erdos141Six

example :
    ({121174811, 121174841, 121174871, 121174901, 121174931, 121174961} : Set ℕ).IsAPAndPrimeProgressionOfLength
      6 :=
  six_consecutive

example : ∃ s : Set ℕ, s.IsAPAndPrimeProgressionOfLength 6 := exists_six

/-- With the accepted length-five witness, both lengths five and six occur. -/
example : ∀ k, 5 ≤ k → k ≤ 6 → ∃ s : Set ℕ, s.IsAPAndPrimeProgressionOfLength k := by
  intro k h5 h6
  obtain rfl | rfl : k = 5 ∨ k = 6 := by omega
  · exact ErdosSwarm.Erdos141Five.exists_five
  · exact exists_six

/-- With FC's length-three theorem and the accepted lengths four and five, every length from
three to six occurs. -/
example : ∀ k, 3 ≤ k → k ≤ 6 → ∃ s : Set ℕ, s.IsAPAndPrimeProgressionOfLength k := by
  intro k h3 h6
  obtain rfl | rfl | rfl | rfl : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  · exact exists_three_consecutive_primes_in_ap
  · exact ErdosSwarm.Erdos141Four.exists_four
  · exact ErdosSwarm.Erdos141Five.exists_five
  · exact exists_six

/--
info: 'ErdosSwarm.Erdos141Six.six_consecutive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos141Six.six_consecutive

/--
info: 'ErdosSwarm.Erdos141Six.exists_six' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos141Six.exists_six

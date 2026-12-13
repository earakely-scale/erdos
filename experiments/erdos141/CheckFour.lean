import ErdosSwarm

/-!
# Erdős #141 for lengths three and four
-/

open Erdos141 ErdosSwarm.Erdos141Four

example : ({251, 257, 263, 269} : Set ℕ).IsAPAndPrimeProgressionOfLength 4 :=
  four_consecutive

example : ∃ s : Set ℕ, s.IsAPAndPrimeProgressionOfLength 4 :=
  exists_four

example : ∀ k ≥ 3, k ≤ 4 → ∃ s : Set ℕ, s.IsAPAndPrimeProgressionOfLength k := by
  intro k hk hk'
  interval_cases k
  · exact exists_three_consecutive_primes_in_ap
  · exact exists_four

/-- info: 'ErdosSwarm.Erdos141Four.four_consecutive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms four_consecutive

/-- info: 'ErdosSwarm.Erdos141Four.exists_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_four

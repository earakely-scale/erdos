import ErdosSwarm

/-! Checks for the main term in the Singer unit sieve. -/
open ErdosSwarm.Erdos30 Finset

example (q : ℕ) :
    let m : ℕ := q^2+q+1
    ((2 : ℝ)^m.primeFactors.card / ∏ p ∈ m.primeFactors, (1 - 1 / (Nat.cast p : ℝ)))^6 ≤
      4000000 * (m : ℝ) := unit_sieve_sixth q

example (q : ℕ) (hq : 2^28 ≤ q) :
    let m : ℕ := q^2+q+1
    2 * 2^m.primeFactors.card * Real.sqrt q <
      (q + 1 : ℝ) * ∏ p ∈ m.primeFactors, (1 - 1 / (Nat.cast p : ℝ)) :=
  twice_unit_sieve_error_lt q hq

example :
    let q : ℕ := 2^28
    let m : ℕ := q^2+q+1
    2 * 2^m.primeFactors.card * Real.sqrt q <
      (q + 1 : ℝ) * ∏ p ∈ m.primeFactors, (1 - 1 / (Nat.cast p : ℝ)) :=
  twice_unit_sieve_error_lt _ le_rfl

#print axioms ErdosSwarm.Erdos30.unit_sieve_sixth
#print axioms ErdosSwarm.Erdos30.twice_unit_sieve_error_lt

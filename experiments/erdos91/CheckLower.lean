import ErdosSwarm

/-! Root-import statements for the trivial lower bound `n ≤ 2 g(n)² + 2` on Erdős #91. -/

open ErdosSwarm.Erdos91 EuclideanGeometry
open _root_.Erdos91

example (A : Finset ℝ²) : A.card ≤ 2 * distinctDistances A ^ 2 + 2 :=
  card_le_two_mul_distinctDistances_sq_add_two A

example (n : ℕ) : n ≤ 2 * minimalDistinctDistances ℝ² n ^ 2 + 2 :=
  le_two_mul_minimalDistinctDistances_sq_add_two n

example : Filter.Tendsto (minimalDistinctDistances ℝ²) Filter.atTop Filter.atTop :=
  tendsto_minimalDistinctDistances_atTop

/-- A sample consequence: `51 ≤ 2 g(51)² + 2` forces `g(51) ≥ 5`. -/
example : 5 ≤ minimalDistinctDistances ℝ² 51 := by
  have h := le_two_mul_minimalDistinctDistances_sq_add_two 51
  by_contra! hlt
  have : minimalDistinctDistances ℝ² 51 ^ 2 ≤ 4 ^ 2 := Nat.pow_le_pow_left (by omega) 2
  omega

#print axioms card_le_two_mul_distinctDistances_sq_add_two
#print axioms le_two_mul_minimalDistinctDistances_sq_add_two
#print axioms tendsto_minimalDistinctDistances_atTop

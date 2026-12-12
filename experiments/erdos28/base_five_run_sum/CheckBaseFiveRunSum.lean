import ErdosSwarm

/-! Check the exact leading-run sum, its upper bound, and direct evaluations for lengths zero to three. -/

open ErdosSwarm.Erdos28Windows Finset

example (k : ℕ) :
    2 * ∑ n ∈ range (5 ^ k), baseFiveRun k n + 3 * 3 ^ k = 3 * 5 ^ k :=
  two_mul_sum_baseFiveRun_add k

example (k : ℕ) : 2 * ∑ n ∈ range (5 ^ k), baseFiveRun k n ≤ 3 * 5 ^ k := by
  rw [← two_mul_sum_baseFiveRun_add k]
  exact Nat.le_add_right _ _

example : (List.range 4).map (fun k => ∑ n ∈ range (5 ^ k), baseFiveRun k n) =
    [0, 3, 24, 147] := by decide +kernel

/-- info: 'ErdosSwarm.Erdos28Windows.two_mul_sum_baseFiveRun_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms two_mul_sum_baseFiveRun_add

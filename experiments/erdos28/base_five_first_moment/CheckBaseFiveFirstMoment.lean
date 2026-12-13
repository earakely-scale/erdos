import ErdosSwarm

/-! The exact first moment of the base-five count `R(n) = sumRep (digitFamily 5 {0, 1, 3}) n`
over a full block `[0, 5^k)`: `7 * ∑_{n < 5^k} R(n) = 6 * 9^k + 2^k`. -/

open AdditiveCombinatorics ErdosSwarm.Erdos28Windows Finset

-- The recurrence `T(k+1) = 6 * 9^k + 2 * T(k)`.
example (k : ℕ) :
    digitPrefixTotal 5 {0, 1, 3} (k + 1) = 6 * 9 ^ k + 2 * digitPrefixTotal 5 {0, 1, 3} k :=
  baseFive_prefixTotal_succ k

-- The closed form `7 * T(k) = 6 * 9^k + 2^k`.
example (k : ℕ) : 7 * digitPrefixTotal 5 {0, 1, 3} k = 6 * 9 ^ k + 2 ^ k :=
  baseFive_prefixTotal k

-- The first moment over a full base-five block.
example (k : ℕ) :
    7 * ∑ n ∈ range (5 ^ k), sumRep (digitFamily 5 {0, 1, 3}) n = 6 * 9 ^ k + 2 ^ k :=
  sum_range_sumRep_baseFive k

-- `k = 2`: `7 * ∑_{n < 25} R(n) = 6 * 81 + 4 = 490`.
example : ∑ n ∈ range 25, sumRep (digitFamily 5 {0, 1, 3}) n = 70 := by
  have h := sum_range_sumRep_baseFive 2
  norm_num only at h
  omega

-- `k = 3`: `7 * ∑_{n < 125} R(n) = 6 * 729 + 8 = 4382`.
example : ∑ n ∈ range 125, sumRep (digitFamily 5 {0, 1, 3}) n = 626 := by
  have h := sum_range_sumRep_baseFive 3
  norm_num only at h
  omega

/-- info: 'ErdosSwarm.Erdos28Windows.sum_range_sumRep_baseFive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sum_range_sumRep_baseFive

/-- info: 'ErdosSwarm.Erdos28Windows.baseFive_prefixTotal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms baseFive_prefixTotal

/-- info: 'ErdosSwarm.Erdos28Windows.baseFive_prefixTotal_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms baseFive_prefixTotal_succ

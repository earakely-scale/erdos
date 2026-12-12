import ErdosSwarm

/-!
# Check: Erdős #148, an explicit upper bound for `F k`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos148/upper_bound/CheckUpperBound.lean`
-/

open ErdosSwarm.Erdos148

-- The element bound, for any reciprocal sum `a / b` with `a, b ≥ 1`.
example (k : ℕ) (S : Finset ℕ) (a b : ℕ) (hk : S.card = k) (hpos : ∀ n ∈ S, 0 < n)
    (ha : 0 < a) (hb : 0 < b) (hs : ∑ n ∈ S, (1 : ℚ) / n = a / b) :
    ∀ n ∈ S, n ≤ (k * b) ^ 2 ^ k :=
  le_of_sum_eq k S a b hk hpos ha hb hs

-- `F k ≤ (k ^ 2 ^ k + 1).choose k`, with FC's `F` and with FC's set written out literally.
example (k : ℕ) : Erdos148.F k ≤ (k ^ 2 ^ k + 1).choose k := F_le_choose k

example (k : ℕ) :
    {S : Finset ℕ | S.card = k ∧ 0 ∉ S ∧ ∑ n ∈ S, (1 : ℚ) / n = 1}.ncard ≤
      (k ^ 2 ^ k + 1).choose k :=
  F_le_choose k

-- `F k ≤ k ^ (k * (2 ^ k + 1))` for `k ≥ 2`.
example (k : ℕ) (hk : 2 ≤ k) : Erdos148.F k ≤ k ^ (k * (2 ^ k + 1)) := F_le_pow hk

-- Instances: `1 = 1/2 + 1/3 + 1/6` (elements at most `3 ^ 8 = 6561`) and
-- `1/2 = 1/3 + 1/6` (`a = 1`, `b = 2`, elements at most `(2 * 2) ^ 4 = 256`).
example : (6 : ℕ) ≤ (3 * 1) ^ 2 ^ 3 :=
  le_of_sum_eq 3 {2, 3, 6} 1 1 (by decide) (by decide) one_pos one_pos
    (by simp [Finset.sum_insert]; norm_num) 6 (by decide)

example : (6 : ℕ) ≤ (2 * 2) ^ 2 ^ 2 :=
  le_of_sum_eq 2 {3, 6} 1 2 (by decide) (by decide) one_pos two_pos
    (by simp [Finset.sum_insert]; norm_num) 6 (by decide)

-- The bound at `k = 2` and `k = 3` against the true values `F 2 = 0` and `F 3 = 1`.
example : Erdos148.F 2 ≤ 2 ^ 10 := F_le_pow (le_refl 2)
example : Erdos148.F 3 ≤ 3 ^ 27 := F_le_pow (by norm_num)

-- Only the three permitted axioms.
/-- info: 'ErdosSwarm.Erdos148.le_of_sum_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms le_of_sum_eq

/-- info: 'ErdosSwarm.Erdos148.F_le_choose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms F_le_choose

/-- info: 'ErdosSwarm.Erdos148.F_le_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms F_le_pow

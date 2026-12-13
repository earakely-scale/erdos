import ErdosSwarm

/-! Check the shifted reset identities: the factorization of every shift `u + i`
(`i ≤ h`), the cross-product identity for two high parts, the case `h = 0`, and the
six specializations `k = 1`, `x = 0`, `h = 1`, `r = 3, 4`, `m = 0, 1, 2`. There
`u = 5 * r` and `T = 25`; the counts match a brute-force count of ordered pairs with
base-five digits in `{0, 1, 3}`. -/

open AdditiveCombinatorics ErdosSwarm.Erdos28Windows
open ErdosSwarm.Erdos28BaseFiveIntervals (sumRep_baseFive_eq_foldl)

example {k x h r : ℕ} (hxh : x + h < 5 ^ k) (hr : r ∈ ({3, 4} : Finset ℕ)) (m : ℕ)
    {i : ℕ} (hi : i ≤ h) :
    sumRep (digitFamily 5 {0, 1, 3}) (x + 5 ^ k * r + i + 5 ^ (k + 1) * m) =
      sumRep (digitFamily 5 {0, 1, 3}) (x + 5 ^ k * r + i) *
        sumRep (digitFamily 5 {0, 1, 3}) m :=
  sumRep_baseFive_shift_mul_of_reset hxh hr m hi

example {k x h r : ℕ} (hxh : x + h < 5 ^ k) (hr : r ∈ ({3, 4} : Finset ℕ)) (m m' : ℕ) :
    sumRep (digitFamily 5 {0, 1, 3}) (x + 5 ^ k * r + 5 ^ (k + 1) * m) *
        sumRep (digitFamily 5 {0, 1, 3}) (x + 5 ^ k * r + h + 5 ^ (k + 1) * m') =
      sumRep (digitFamily 5 {0, 1, 3}) (x + 5 ^ k * r + h + 5 ^ (k + 1) * m) *
        sumRep (digitFamily 5 {0, 1, 3}) (x + 5 ^ k * r + 5 ^ (k + 1) * m') :=
  sumRep_baseFive_cross_of_reset hxh hr m m'

example {k x h r : ℕ} (hxh : x + h < 5 ^ k) (hr : r ∈ ({3, 4} : Finset ℕ)) (m m' : ℕ)
    {i j : ℕ} (hi : i ≤ h) (hj : j ≤ h) :
    sumRep (digitFamily 5 {0, 1, 3}) (x + 5 ^ k * r + i + 5 ^ (k + 1) * m) *
        sumRep (digitFamily 5 {0, 1, 3}) (x + 5 ^ k * r + j + 5 ^ (k + 1) * m') =
      sumRep (digitFamily 5 {0, 1, 3}) (x + 5 ^ k * r + j + 5 ^ (k + 1) * m) *
        sumRep (digitFamily 5 {0, 1, 3}) (x + 5 ^ k * r + i + 5 ^ (k + 1) * m') :=
  sumRep_baseFive_cross_shift_of_reset hxh hr m m' hi hj

/- The case `h = 0`: the factorization is the reset theorem itself, and the
cross-product identity holds for both high parts. -/

example {k x r : ℕ} (hx : x < 5 ^ k) (hr : r ∈ ({3, 4} : Finset ℕ)) (m : ℕ) :
    sumRep (digitFamily 5 {0, 1, 3}) (x + 5 ^ k * r + 0 + 5 ^ (k + 1) * m) =
      sumRep (digitFamily 5 {0, 1, 3}) (x + 5 ^ k * r + 0) *
        sumRep (digitFamily 5 {0, 1, 3}) m :=
  sumRep_baseFive_shift_mul_of_reset (h := 0) (by simpa using hx) hr m le_rfl

example {k x r : ℕ} (hx : x < 5 ^ k) (hr : r ∈ ({3, 4} : Finset ℕ)) (m m' : ℕ) :
    sumRep (digitFamily 5 {0, 1, 3}) (x + 5 ^ k * r + 5 ^ (k + 1) * m) *
        sumRep (digitFamily 5 {0, 1, 3}) (x + 5 ^ k * r + 0 + 5 ^ (k + 1) * m') =
      sumRep (digitFamily 5 {0, 1, 3}) (x + 5 ^ k * r + 0 + 5 ^ (k + 1) * m) *
        sumRep (digitFamily 5 {0, 1, 3}) (x + 5 ^ k * r + 5 ^ (k + 1) * m') :=
  sumRep_baseFive_cross_of_reset (h := 0) (by simpa using hx) hr m m'

/- The six specializations `k = 1`, `x = 0`, `h = 1`, `r ∈ {3, 4}`, `m ∈ {0, 1, 2}`.
Each states the factorization at the shifts `0` and `1` and the cross-product
identity against the high part `m' = 0`, all at the literal targets. -/

/-- `r = 3`, `m = 0`: the targets `15, 16`. -/
theorem checkResetShift_three_zero :
    sumRep (digitFamily 5 {0, 1, 3}) 15 =
        sumRep (digitFamily 5 {0, 1, 3}) 15 * sumRep (digitFamily 5 {0, 1, 3}) 0 ∧
      sumRep (digitFamily 5 {0, 1, 3}) 16 =
        sumRep (digitFamily 5 {0, 1, 3}) 16 * sumRep (digitFamily 5 {0, 1, 3}) 0 ∧
      sumRep (digitFamily 5 {0, 1, 3}) 15 * sumRep (digitFamily 5 {0, 1, 3}) 16 =
        sumRep (digitFamily 5 {0, 1, 3}) 16 * sumRep (digitFamily 5 {0, 1, 3}) 15 :=
  ⟨sumRep_baseFive_shift_mul_of_reset (k := 1) (x := 0) (h := 1) (r := 3)
      (by decide) (by decide) 0 (Nat.zero_le 1),
    sumRep_baseFive_shift_mul_of_reset (k := 1) (x := 0) (h := 1) (r := 3)
      (by decide) (by decide) 0 le_rfl,
    sumRep_baseFive_cross_of_reset (k := 1) (x := 0) (h := 1) (r := 3)
      (by decide) (by decide) 0 0⟩

/-- `r = 3`, `m = 1`: the targets `40, 41`. -/
theorem checkResetShift_three_one :
    sumRep (digitFamily 5 {0, 1, 3}) 40 =
        sumRep (digitFamily 5 {0, 1, 3}) 15 * sumRep (digitFamily 5 {0, 1, 3}) 1 ∧
      sumRep (digitFamily 5 {0, 1, 3}) 41 =
        sumRep (digitFamily 5 {0, 1, 3}) 16 * sumRep (digitFamily 5 {0, 1, 3}) 1 ∧
      sumRep (digitFamily 5 {0, 1, 3}) 40 * sumRep (digitFamily 5 {0, 1, 3}) 16 =
        sumRep (digitFamily 5 {0, 1, 3}) 41 * sumRep (digitFamily 5 {0, 1, 3}) 15 :=
  ⟨sumRep_baseFive_shift_mul_of_reset (k := 1) (x := 0) (h := 1) (r := 3)
      (by decide) (by decide) 1 (Nat.zero_le 1),
    sumRep_baseFive_shift_mul_of_reset (k := 1) (x := 0) (h := 1) (r := 3)
      (by decide) (by decide) 1 le_rfl,
    sumRep_baseFive_cross_of_reset (k := 1) (x := 0) (h := 1) (r := 3)
      (by decide) (by decide) 1 0⟩

/-- `r = 3`, `m = 2`: the targets `65, 66`. -/
theorem checkResetShift_three_two :
    sumRep (digitFamily 5 {0, 1, 3}) 65 =
        sumRep (digitFamily 5 {0, 1, 3}) 15 * sumRep (digitFamily 5 {0, 1, 3}) 2 ∧
      sumRep (digitFamily 5 {0, 1, 3}) 66 =
        sumRep (digitFamily 5 {0, 1, 3}) 16 * sumRep (digitFamily 5 {0, 1, 3}) 2 ∧
      sumRep (digitFamily 5 {0, 1, 3}) 65 * sumRep (digitFamily 5 {0, 1, 3}) 16 =
        sumRep (digitFamily 5 {0, 1, 3}) 66 * sumRep (digitFamily 5 {0, 1, 3}) 15 :=
  ⟨sumRep_baseFive_shift_mul_of_reset (k := 1) (x := 0) (h := 1) (r := 3)
      (by decide) (by decide) 2 (Nat.zero_le 1),
    sumRep_baseFive_shift_mul_of_reset (k := 1) (x := 0) (h := 1) (r := 3)
      (by decide) (by decide) 2 le_rfl,
    sumRep_baseFive_cross_of_reset (k := 1) (x := 0) (h := 1) (r := 3)
      (by decide) (by decide) 2 0⟩

/-- `r = 4`, `m = 0`: the targets `20, 21`. -/
theorem checkResetShift_four_zero :
    sumRep (digitFamily 5 {0, 1, 3}) 20 =
        sumRep (digitFamily 5 {0, 1, 3}) 20 * sumRep (digitFamily 5 {0, 1, 3}) 0 ∧
      sumRep (digitFamily 5 {0, 1, 3}) 21 =
        sumRep (digitFamily 5 {0, 1, 3}) 21 * sumRep (digitFamily 5 {0, 1, 3}) 0 ∧
      sumRep (digitFamily 5 {0, 1, 3}) 20 * sumRep (digitFamily 5 {0, 1, 3}) 21 =
        sumRep (digitFamily 5 {0, 1, 3}) 21 * sumRep (digitFamily 5 {0, 1, 3}) 20 :=
  ⟨sumRep_baseFive_shift_mul_of_reset (k := 1) (x := 0) (h := 1) (r := 4)
      (by decide) (by decide) 0 (Nat.zero_le 1),
    sumRep_baseFive_shift_mul_of_reset (k := 1) (x := 0) (h := 1) (r := 4)
      (by decide) (by decide) 0 le_rfl,
    sumRep_baseFive_cross_of_reset (k := 1) (x := 0) (h := 1) (r := 4)
      (by decide) (by decide) 0 0⟩

/-- `r = 4`, `m = 1`: the targets `45, 46`. -/
theorem checkResetShift_four_one :
    sumRep (digitFamily 5 {0, 1, 3}) 45 =
        sumRep (digitFamily 5 {0, 1, 3}) 20 * sumRep (digitFamily 5 {0, 1, 3}) 1 ∧
      sumRep (digitFamily 5 {0, 1, 3}) 46 =
        sumRep (digitFamily 5 {0, 1, 3}) 21 * sumRep (digitFamily 5 {0, 1, 3}) 1 ∧
      sumRep (digitFamily 5 {0, 1, 3}) 45 * sumRep (digitFamily 5 {0, 1, 3}) 21 =
        sumRep (digitFamily 5 {0, 1, 3}) 46 * sumRep (digitFamily 5 {0, 1, 3}) 20 :=
  ⟨sumRep_baseFive_shift_mul_of_reset (k := 1) (x := 0) (h := 1) (r := 4)
      (by decide) (by decide) 1 (Nat.zero_le 1),
    sumRep_baseFive_shift_mul_of_reset (k := 1) (x := 0) (h := 1) (r := 4)
      (by decide) (by decide) 1 le_rfl,
    sumRep_baseFive_cross_of_reset (k := 1) (x := 0) (h := 1) (r := 4)
      (by decide) (by decide) 1 0⟩

/-- `r = 4`, `m = 2`: the targets `70, 71`. -/
theorem checkResetShift_four_two :
    sumRep (digitFamily 5 {0, 1, 3}) 70 =
        sumRep (digitFamily 5 {0, 1, 3}) 20 * sumRep (digitFamily 5 {0, 1, 3}) 2 ∧
      sumRep (digitFamily 5 {0, 1, 3}) 71 =
        sumRep (digitFamily 5 {0, 1, 3}) 21 * sumRep (digitFamily 5 {0, 1, 3}) 2 ∧
      sumRep (digitFamily 5 {0, 1, 3}) 70 * sumRep (digitFamily 5 {0, 1, 3}) 21 =
        sumRep (digitFamily 5 {0, 1, 3}) 71 * sumRep (digitFamily 5 {0, 1, 3}) 20 :=
  ⟨sumRep_baseFive_shift_mul_of_reset (k := 1) (x := 0) (h := 1) (r := 4)
      (by decide) (by decide) 2 (Nat.zero_le 1),
    sumRep_baseFive_shift_mul_of_reset (k := 1) (x := 0) (h := 1) (r := 4)
      (by decide) (by decide) 2 le_rfl,
    sumRep_baseFive_cross_of_reset (k := 1) (x := 0) (h := 1) (r := 4)
      (by decide) (by decide) 2 0⟩

/-- The concrete counts at the twelve targets: `R(5r + i + 25m) = R(5r + i) * R(m)`
with `R(15), R(16), R(20), R(21) = 2, 5, 2, 6` and `R(0), R(1), R(2) = 1, 2, 1`. -/
theorem checkResetShift_counts :
    [15, 16, 40, 41, 65, 66, 20, 21, 45, 46, 70, 71].map
        (sumRep (digitFamily 5 {0, 1, 3})) = [2, 5, 4, 10, 2, 5, 2, 6, 4, 12, 2, 6] ∧
      [0, 1, 2].map (sumRep (digitFamily 5 {0, 1, 3})) = [1, 2, 1] := by
  simp only [List.map_cons, List.map_nil, sumRep_baseFive_eq_foldl]
  decide

/-- info: 'ErdosSwarm.Erdos28Windows.sumRep_baseFive_shift_mul_of_reset' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sumRep_baseFive_shift_mul_of_reset

/-- info: 'ErdosSwarm.Erdos28Windows.sumRep_baseFive_cross_shift_of_reset' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sumRep_baseFive_cross_shift_of_reset

/-- info: 'ErdosSwarm.Erdos28Windows.sumRep_baseFive_cross_of_reset' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sumRep_baseFive_cross_of_reset

/-- info: 'checkResetShift_three_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkResetShift_three_one

/-- info: 'checkResetShift_four_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkResetShift_four_two

/-- info: 'checkResetShift_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkResetShift_counts

import ErdosSwarm

/-!
# Check: Erdős #148, the six four-term solutions (step 1 of `F 4 = 6`)

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos148/four_terms/CheckFourTerms.lean`
-/

-- `tuple_cases`, restated: the only `0 < x < y < z < w` with
-- `yzw + xzw + xyw + xyz = xyzw` are the six listed tuples.
example {x y z w : ℕ} (hx : 0 < x) (hxy : x < y) (hyz : y < z) (hzw : z < w)
    (h : y * z * w + x * z * w + x * y * w + x * y * z = x * y * z * w) :
    (x = 2 ∧ y = 3 ∧ z = 7 ∧ w = 42) ∨ (x = 2 ∧ y = 3 ∧ z = 8 ∧ w = 24) ∨
      (x = 2 ∧ y = 3 ∧ z = 9 ∧ w = 18) ∨ (x = 2 ∧ y = 3 ∧ z = 10 ∧ w = 15) ∨
      (x = 2 ∧ y = 4 ∧ z = 5 ∧ w = 20) ∨ (x = 2 ∧ y = 4 ∧ z = 6 ∧ w = 12) :=
  ErdosSwarm.Erdos148.tuple_cases hx hxy hyz hzw h

-- All six tuples are increasing, start above 0 and satisfy the cleared equation.
example : ∀ t ∈ [(2, 3, 7, 42), (2, 3, 8, 24), (2, 3, 9, 18), (2, 3, 10, 15), (2, 4, 5, 20),
    (2, 4, 6, 12)], match t with
    | (x, y, z, w) => 0 < x ∧ x < y ∧ y < z ∧ z < w ∧
        y * z * w + x * z * w + x * y * w + x * y * z = x * y * z * w := by
  decide

-- The same six tuples in unit-fraction form.
example : (1 : ℚ) / 2 + 1 / 3 + 1 / 7 + 1 / 42 = 1 ∧ (1 : ℚ) / 2 + 1 / 3 + 1 / 8 + 1 / 24 = 1 ∧
    (1 : ℚ) / 2 + 1 / 3 + 1 / 9 + 1 / 18 = 1 ∧ (1 : ℚ) / 2 + 1 / 3 + 1 / 10 + 1 / 15 = 1 ∧
    (1 : ℚ) / 2 + 1 / 4 + 1 / 5 + 1 / 20 = 1 ∧ (1 : ℚ) / 2 + 1 / 4 + 1 / 6 + 1 / 12 = 1 := by
  norm_num

-- A near miss is excluded: (2, 3, 7, 43) is increasing but fails the equation.
example : ¬ (3 * 7 * 43 + 2 * 7 * 43 + 2 * 3 * 43 + 2 * 3 * 7 = 2 * 3 * 7 * 43) := by
  decide

/-- info: 'ErdosSwarm.Erdos148.tuple_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos148.tuple_cases

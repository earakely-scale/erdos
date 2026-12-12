import Mathlib.Tactic

/-!
# Erdős #148: the four-term solutions of `1 = 1/x + 1/y + 1/z + 1/w`

FC `Erdos148.F_first_values` (category `test`) needs `F 4 = 6`; FC proves only `F 1`, `F 2` and
`F 3`. This module does the case analysis behind `F 4 = 6`, cleared of denominators.

`tuple_cases`: if `0 < x < y < z < w` and `yzw + xzw + xyw + xyz = xyzw`, then `(x, y, z, w)` is
one of `(2,3,7,42)`, `(2,3,8,24)`, `(2,3,9,18)`, `(2,3,10,15)`, `(2,4,5,20)`, `(2,4,6,12)`.

Each of `xzw`, `xyw`, `xyz` is below `yzw`, so `x · yzw < 4 · yzw` and `x < 4`.
* `x = 1`: the right side `yzw` is below the left side.
* `x = 2`: `yzw = 2zw + 2yw + 2yz < 6zw`, so `y < 6`.
  * `y = 3`: `zw = 6w + 6z < 12w`, so `z < 12`.
  * `y = 4`: `zw = 4w + 4z < 8w`, so `z < 8`.
  * `y = 5`: `3zw = 10w + 10z < 20w`, so `z < 7`.
  For each `z` the equation is linear in `w`, and `omega` solves it.
* `x = 3`: `2yzw = 3zw + 3yw + 3yz < 9zw` gives `y = 4`; then `5zw = 12w + 12z < 24w` gives
  `z < 5`, which contradicts `4 < z`.
-/

namespace ErdosSwarm.Erdos148

/-- The six increasing solutions of `1/x + 1/y + 1/z + 1/w = 1` in positive integers, with the
denominators cleared. -/
theorem tuple_cases {x y z w : ℕ} (hx : 0 < x) (hxy : x < y) (hyz : y < z) (hzw : z < w)
    (h : y * z * w + x * z * w + x * y * w + x * y * z = x * y * z * w) :
    (x = 2 ∧ y = 3 ∧ z = 7 ∧ w = 42) ∨ (x = 2 ∧ y = 3 ∧ z = 8 ∧ w = 24) ∨
      (x = 2 ∧ y = 3 ∧ z = 9 ∧ w = 18) ∨ (x = 2 ∧ y = 3 ∧ z = 10 ∧ w = 15) ∨
      (x = 2 ∧ y = 4 ∧ z = 5 ∧ w = 20) ∨ (x = 2 ∧ y = 4 ∧ z = 6 ∧ w = 12) := by
  have hy : 0 < y := by omega
  have hz : 0 < z := by omega
  have hw : 0 < w := by omega
  have hzw0 : 0 < z * w := Nat.mul_pos hz hw
  have hyw0 : 0 < y * w := Nat.mul_pos hy hw
  have hyzw0 : 0 < y * z * w := Nat.mul_pos (Nat.mul_pos hy hz) hw
  -- `x < 4`
  have hx4 : x < 4 := by
    by_contra hc
    have h1 : 4 * (y * z * w) ≤ x * (y * z * w) := Nat.mul_le_mul_right _ (by omega)
    have h2 : x * z * w < y * z * w :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hxy hz) hw
    have h3 : x * y * w < y * z * w := by
      rw [show x * y * w = y * x * w by ring]
      exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left (by omega) hy) hw
    have h4 : x * y * z < y * z * w := by
      rw [show x * y * z = y * z * x by ring]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos hy hz)
    nlinarith
  interval_cases x
  · -- `x = 1`
    nlinarith
  · -- `x = 2`: `y < 6`
    have hy6 : y < 6 := by
      by_contra hc
      have h1 : 6 * (z * w) ≤ y * (z * w) := Nat.mul_le_mul_right _ (by omega)
      have h2 : y * w < z * w := Nat.mul_lt_mul_of_pos_right hyz hw
      have h3 : y * z < z * w := by
        rw [show y * z = z * y by ring]
        exact Nat.mul_lt_mul_of_pos_left (by omega) hz
      nlinarith
    interval_cases y
    · -- `y = 3`: `z < 12`
      have hz12 : z < 12 := by
        by_contra hc
        have h1 : 12 * w ≤ z * w := Nat.mul_le_mul_right _ (by omega)
        nlinarith
      interval_cases z <;> omega
    · -- `y = 4`: `z < 8`
      have hz8 : z < 8 := by
        by_contra hc
        have h1 : 8 * w ≤ z * w := Nat.mul_le_mul_right _ (by omega)
        nlinarith
      interval_cases z <;> omega
    · -- `y = 5`: `z < 7`
      have hz7 : z < 7 := by
        by_contra hc
        have h1 : 7 * w ≤ z * w := Nat.mul_le_mul_right _ (by omega)
        nlinarith
      interval_cases z
      omega
  · -- `x = 3`: `y = 4`, then `z < 5`
    have hy5 : y < 5 := by
      by_contra hc
      have h1 : 5 * (z * w) ≤ y * (z * w) := Nat.mul_le_mul_right _ (by omega)
      have h2 : y * w < z * w := Nat.mul_lt_mul_of_pos_right hyz hw
      have h3 : y * z < z * w := by
        rw [show y * z = z * y by ring]
        exact Nat.mul_lt_mul_of_pos_left (by omega) hz
      nlinarith
    interval_cases y
    have h1 : 5 * w ≤ z * w := Nat.mul_le_mul_right _ (by omega)
    nlinarith

end ErdosSwarm.Erdos148

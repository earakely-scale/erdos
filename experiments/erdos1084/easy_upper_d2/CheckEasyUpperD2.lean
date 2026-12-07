import ErdosSwarm

/-!
# Check: Erdős #1084, `Erdos1084.erdos_1084.variants.easy_upper_d2` (`f₂(n) < 3n`)

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos1084/easy_upper_d2/CheckEasyUpperD2.lean`
-/

open scoped EuclideanGeometry

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos1084.erdos_1084.variants.easy_upper_d2 :=
  ErdosSwarm.Results.erdos_1084_variants_easy_upper_d2

-- The same statement, written out token for token as in FC 1084.lean:59.
section Literal

open Finset Filter Metric Real Erdos1084

variable {n : ℕ}

example (hn : n ≠ 0) : f 2 n < 3 * n := ErdosSwarm.Results.erdos_1084_variants_easy_upper_d2 hn

end Literal

-- The definition unfolded: the supremum over `1`-separated `n`-sets of the plane.
example (n : ℕ) (hn : n ≠ 0) : (⨆ (s : Finset (ℝ^2)) (_ : s.card = n)
    (_ : Metric.IsSeparated' 1 (s : Set (ℝ^2))), unitDistNum s) < 3 * n :=
  ErdosSwarm.Erdos1084.f_two_lt hn

-- The slightly stronger bound `f₂(n) ≤ 3 (n - 1)`, for every `n` (also `n = 0`).
example (n : ℕ) : Erdos1084.f 2 n ≤ 3 * (n - 1) := ErdosSwarm.Erdos1084.f_two_le n

-- Small values: no unit pair among `0` or `1` points; at most `18` among `7` points (the hexagon
-- with its centre has `12`).
example : Erdos1084.f 2 0 = 0 := Nat.le_zero.1 (ErdosSwarm.Erdos1084.f_two_le 0)
example : Erdos1084.f 2 1 = 0 := Nat.le_zero.1 (ErdosSwarm.Erdos1084.f_two_le 1)
example : Erdos1084.f 2 7 ≤ 18 := ErdosSwarm.Erdos1084.f_two_le 7

-- The finite-set bound behind it, for any `1`-separated finite set of the plane.
example (s : Finset (ℝ^2)) (hs : Metric.IsSeparated' 1 (s : Set (ℝ^2))) :
    unitDistNum s ≤ 3 * (s.card - 1) :=
  ErdosSwarm.Erdos1084.unitDistNum_le_plane s hs

-- The packing step: at most three neighbours at distance `1` in an upward direction.
open scoped Classical in
example (s : Finset (ℝ^2)) (hs : Metric.IsSeparated' 1 (s : Set (ℝ^2))) (x : ℝ^2) :
    (s.filter fun y => dist y x = 1 ∧
      ErdosSwarm.Erdos1084.Up (ErdosSwarm.Erdos1084.toC y - ErdosSwarm.Erdos1084.toC x)).card
      ≤ 3 :=
  ErdosSwarm.Erdos1084.card_up_neighbours_le_three hs x

-- The angle step: unit vectors with arguments less than `π / 3` apart are less than `1` apart.
example : ‖(1 : ℂ) - Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I)‖ < 1 := by
  have harg : Complex.arg (Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I)) = Real.pi / 4 := by
    rw [Complex.arg_exp_mul_I, toIocMod_eq_self]
    constructor <;> linarith [Real.pi_pos]
  refine ErdosSwarm.Erdos1084.norm_sub_lt_one (by simp) (Complex.norm_exp_ofReal_mul_I _) ?_
  rw [harg, Complex.arg_one, zero_sub, abs_neg, abs_of_pos (by positivity)]
  linarith [Real.pi_pos]

-- Exactly one of `z`, `-z` is up for `z ≠ 0`; `1` is up and `-1` is not.
example : ErdosSwarm.Erdos1084.Up 1 ∧ ¬ ErdosSwarm.Erdos1084.Up (-1) := by
  simp [ErdosSwarm.Erdos1084.Up]

#print axioms ErdosSwarm.Results.erdos_1084_variants_easy_upper_d2
#print axioms ErdosSwarm.Erdos1084.f_two_le
#print axioms ErdosSwarm.Erdos1084.unitDistNum_le_plane

import ErdosSwarm

/-!
# Check: Erdős #652, the upper half of `erdos_652.variants.order_sqrt`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos652/CheckSqrtUpper.lean`

The module `ErdosSwarm.Erdos652SqrtUpper` proves `α_k ≤ 4√k` for `k ≥ 1`. This is a partial
result: FC's `order_sqrt` also needs the lower half `c√k ≤ α_k` (Mathialagan), which is not
proved, so there is no Results entry.
-/

section Literal

open Filter
open scoped EuclideanGeometry

namespace Erdos652

-- `AdmissibleConstant k (4√k)` for `k ≥ 1`, with `AdmissibleConstant` unfolded as in
-- FC 652.lean:42-46.
open scoped Classical in
example (k : ℕ) (hk : 1 ≤ k) : 0 < 4 * Real.sqrt k ∧ ∀ᶠ n : ℕ in atTop, ∃ points : Finset ℝ²,
    points.card = n ∧
      k ≤ (points.filter fun point => (distinctDistancesFrom points point : ℝ) <
        4 * Real.sqrt k * Real.sqrt n).card :=
  ErdosSwarm.Erdos652.admissibleConstant_sqrt hk

-- `α_k ≤ 4√k`, with `alpha` unfolded as in FC 652.lean:50-51.
example (k : ℕ) (hk : 1 ≤ k) : sInf {a | AdmissibleConstant k a} ≤ 4 * Real.sqrt k :=
  ErdosSwarm.Erdos652.alpha_le_sqrt hk

-- The upper half of FC 652.lean:132-135, written out.
example : ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, alpha k ≤ C * Real.sqrt k :=
  ErdosSwarm.Erdos652.order_sqrt_upper

-- The reduction: the lower half alone gives FC's `order_sqrt`, taken verbatim by `type_of%`.
example (h : ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, c * Real.sqrt k ≤ alpha k) :
    type_of% @_root_.Erdos652.erdos_652.variants.order_sqrt :=
  ErdosSwarm.Erdos652.order_sqrt_of_lower h

-- The same, with FC's statement written out token for token (FC 652.lean:132-135).
example (h : ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, c * Real.sqrt k ≤ alpha k) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ k : ℕ in atTop,
      c * Real.sqrt k ≤ alpha k ∧ alpha k ≤ C * Real.sqrt k :=
  ErdosSwarm.Erdos652.order_sqrt_of_lower h

end Erdos652

end Literal

section Cases

open Filter
open scoped EuclideanGeometry
open ErdosSwarm.Erdos652

-- Instances: `α₁ ≤ 4`, `α₄ ≤ 8`, `α₁₀₀ ≤ 40`. The accepted Elekes bound gives only
-- `α₁₀₀ ≤ 202`.
example : Erdos652.alpha 1 ≤ 4 := by
  have h := alpha_le_sqrt (k := 1) le_rfl
  norm_num at h
  exact h

example : Erdos652.alpha 4 ≤ 8 := by
  have h := alpha_le_sqrt (k := 4) (by norm_num)
  rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
  linarith

example : Erdos652.alpha 100 ≤ 40 := by
  have h := alpha_le_sqrt (k := 100) (by norm_num)
  rw [show ((100 : ℕ) : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
  linarith

example : Erdos652.alpha 100 ≤ 202 := by
  have h := alpha_le 100
  norm_num at h
  exact h

-- A concrete squared distance on the rectangle grid: `X = 2`, `z = 5 ≥ X` is allowed. From
-- `c₃ = (3, 0)` to `g(1, 5) = (1, √(2² + 5 − 1²))` it is `X² + z − 2ix + i² = 4 + 5 − 6 + 9 = 12`.
example : dist (gridPt 2 1 5) (centre 3) = Real.sqrt 12 := by
  rw [dist_gridPt_centre (by norm_num)]
  norm_num

-- Rectangle grid points with equal `x` and different `z ≥ X` are distinct.
example : gridPt 2 1 3 ≠ gridPt 2 1 7 := fun h => by
  have := gridPt_injOn_rect 2 8 (x₁ := (1, 3)) (x₂ := (1, 7)) (by simp) (by simp) h
  simp at this

-- The arithmetic step: `√k · ⌊√⌊n/k⌋⌋ ≤ √n` at `k = 4`, `n = 100` (`⌊√25⌋ = 5`, `2 · 5 = 10`).
example : Real.sqrt 4 * (Nat.sqrt (100 / 4) : ℝ) ≤ Real.sqrt 100 := by
  exact_mod_cast sqrt_mul_nat_sqrt_div_le 4 100

end Cases

/--
info: 'ErdosSwarm.Erdos652.admissibleConstant_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos652.admissibleConstant_sqrt

/--
info: 'ErdosSwarm.Erdos652.alpha_le_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos652.alpha_le_sqrt

/--
info: 'ErdosSwarm.Erdos652.order_sqrt_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos652.order_sqrt_upper

/--
info: 'ErdosSwarm.Erdos652.order_sqrt_of_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos652.order_sqrt_of_lower

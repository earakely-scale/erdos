import ErdosSwarm

/-!
Fixture for Erdős #507, the sharp three-point value `α 3 = 3√3/4` in the unit disk.
Run from the repository root with `lake env lean -DwarningAsError=true` on this file.
-/

open scoped EuclideanGeometry

/-- `α` and `minTriangleArea` are the Formal Conjectures definitions, unchanged. -/
example (n : ℕ) : _root_.Erdos507.α n = sSup (_root_.Erdos507.minTriangleArea '' { S : Finset ℝ² |
    S.card = n ∧ ↑S ⊆ Metric.closedBall (0 : ℝ²) 1 ∧ ¬ Collinear ℝ (S : Set ℝ²) }) := rfl

example (S : Finset ℝ²) : _root_.Erdos507.minTriangleArea S =
    sInf {abs (EuclideanGeometry.triangle_area (p 0) (p 1) (p 2)) |
      (p : Fin 3 → ℝ²) (_ : Function.Injective p) (_ : ∀ i, p i ∈ S)} := rfl

/-- The sharp value. -/
example : _root_.Erdos507.α 3 = 3 * Real.sqrt 3 / 4 := ErdosSwarm.Erdos507.α_three

/-- The arbitrary three-point bound: any three points of the closed unit disk span a triangle
of area at most `3√3/4`. -/
example (a b c : ℝ²) (ha : a ∈ Metric.closedBall (0 : ℝ²) 1)
    (hb : b ∈ Metric.closedBall (0 : ℝ²) 1) (hc : c ∈ Metric.closedBall (0 : ℝ²) 1) :
    |EuclideanGeometry.triangle_area a b c| ≤ 3 * Real.sqrt 3 / 4 :=
  ErdosSwarm.Erdos507.abs_triangle_area_le_of_mem_closedBall ha hb hc

/-- Weitzenböck's inequality, the step behind it. -/
example (a b c : ℝ²) :
    4 * Real.sqrt 3 * |EuclideanGeometry.triangle_area a b c| ≤
      dist a b ^ 2 + dist b c ^ 2 + dist c a ^ 2 :=
  ErdosSwarm.Erdos507.four_mul_sqrt_three_mul_abs_triangle_area_le a b c

/-- The equilateral witness: the three listed vertices, `(1, 0)` and `(-1/2, ±√3/2)`. -/
example : ErdosSwarm.Erdos507.equilateral =
    {!₂[1, 0], !₂[-1 / 2, Real.sqrt 3 / 2], !₂[-1 / 2, -(Real.sqrt 3 / 2)]} := rfl

/-- It is an admissible configuration for `α 3`: three points, in the disk, not collinear. -/
example : ErdosSwarm.Erdos507.equilateral.card = 3 ∧
    (ErdosSwarm.Erdos507.equilateral : Set ℝ²) ⊆ Metric.closedBall (0 : ℝ²) 1 ∧
    ¬ Collinear ℝ (ErdosSwarm.Erdos507.equilateral : Set ℝ²) :=
  ⟨ErdosSwarm.Erdos507.card_equilateral, ErdosSwarm.Erdos507.equilateral_subset_closedBall,
    ErdosSwarm.Erdos507.not_collinear_equilateral⟩

/-- Its triangle has signed area `3√3/4`, and its `minTriangleArea` is `3√3/4`. -/
example : EuclideanGeometry.triangle_area !₂[1, 0] !₂[-1 / 2, Real.sqrt 3 / 2]
    !₂[-1 / 2, -(Real.sqrt 3 / 2)] = 3 * Real.sqrt 3 / 4 :=
  ErdosSwarm.Erdos507.triangle_area_equilateral

example : _root_.Erdos507.minTriangleArea ErdosSwarm.Erdos507.equilateral =
    3 * Real.sqrt 3 / 4 :=
  ErdosSwarm.Erdos507.minTriangleArea_equilateral

/-- A numeric sanity check: `1.29 < α 3 < 1.3`. -/
example : 1.29 < _root_.Erdos507.α 3 ∧ _root_.Erdos507.α 3 < 1.3 := by
  rw [ErdosSwarm.Erdos507.α_three]
  have h1 : (1.72 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt 3 < 1.733 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

#print axioms ErdosSwarm.Erdos507.α_three
#print axioms ErdosSwarm.Erdos507.abs_triangle_area_le_of_mem_closedBall
#print axioms ErdosSwarm.Erdos507.minTriangleArea_equilateral

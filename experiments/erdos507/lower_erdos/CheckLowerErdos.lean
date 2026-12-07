import ErdosSwarm

/-!
Fixture for Erdős #507, `erdos_507.variants.lower_erdos` (`α(n) ≫ 1/n²`).
Run from the repository root with `lake env lean -DwarningAsError=true` on this file.
-/

open Asymptotics Filter
open scoped EuclideanGeometry

/-- The Results export has the verbatim FC type. -/
example : type_of% @_root_.Erdos507.erdos_507.variants.lower_erdos :=
  ErdosSwarm.Results.erdos_507_variants_lower_erdos

/-- The same statement, written out literally (`f ≫ g` is `g =O[atTop] f`). -/
example : IsBigO atTop (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) (Erdos507.α : ℕ → ℝ) :=
  ErdosSwarm.Results.erdos_507_variants_lower_erdos

/-- The explicit bound: `1/(32 n²) ≤ α n` for `n ≥ 8`, next to the upper bound `16/n`. -/
example (n : ℕ) (hn : 8 ≤ n) : 1 / (32 * (n : ℝ) ^ 2) ≤ Erdos507.α n ∧ Erdos507.α n ≤ 16 / n :=
  ⟨ErdosSwarm.Erdos507.le_α n hn, ErdosSwarm.Erdos507.α_le n hn⟩

/-- Instances: `α 8 ≥ 1/2048` and `α 100 ≥ 1/320000`. -/
example : (1 : ℝ) / 2048 ≤ Erdos507.α 8 := by
  have := ErdosSwarm.Erdos507.le_α 8 le_rfl; norm_num at this; linarith

example : (1 : ℝ) / 320000 ≤ Erdos507.α 100 := by
  have := ErdosSwarm.Erdos507.le_α 100 (by norm_num); norm_num at this; linarith

/-- The shoelace formula for `triangle_area`. -/
example (a b c : ℝ²) : EuclideanGeometry.triangle_area a b c =
    ((a 0 - c 0) * (b 1 - c 1) - (b 0 - c 0) * (a 1 - c 1)) / 2 :=
  ErdosSwarm.Erdos507.triangle_area_eq a b c

/-- Collinear points span area zero. -/
example {s : Set ℝ²} (hs : Collinear ℝ s) {a b c : ℝ²} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) :
    EuclideanGeometry.triangle_area a b c = 0 :=
  ErdosSwarm.Erdos507.triangle_area_eq_zero_of_collinear hs ha hb hc

/-- At `p = 5`: `x² mod 5` is `0, 1, 4` at `x = 0, 1, 2`, and the area numerator is
`(0 - 2)(1 - 4) - (1 - 2)(0 - 4) = 2`, so the triangle has area `2/200 = 1/100`. -/
example : ErdosSwarm.Erdos507.areaNum 5 0 1 2 = 2 := by decide

example : EuclideanGeometry.triangle_area (ErdosSwarm.Erdos507.parabolaPt 5 0)
    (ErdosSwarm.Erdos507.parabolaPt 5 1) (ErdosSwarm.Erdos507.parabolaPt 5 2) = 1 / 100 := by
  rw [ErdosSwarm.Erdos507.triangle_area_parabolaPt (by norm_num),
    show ErdosSwarm.Erdos507.areaNum 5 0 1 2 = 2 by decide]
  norm_num

/-- The numerator is nonzero mod `p` for distinct `x, y, z < p`, so areas are `≥ 1/(8p²)`. -/
example : 1 / (8 * ((7 : ℕ) : ℝ) ^ 2) ≤ |EuclideanGeometry.triangle_area
    (ErdosSwarm.Erdos507.parabolaPt 7 3) (ErdosSwarm.Erdos507.parabolaPt 7 5)
    (ErdosSwarm.Erdos507.parabolaPt 7 6)| :=
  ErdosSwarm.Erdos507.le_abs_triangle_area_parabolaPt (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Erdős's set at `p = 11`, `n = 8`: eight points in the unit disk, not collinear, with
`minTriangleArea ≥ 1/968`. -/
example : (ErdosSwarm.Erdos507.erdosSet 11 8).card = 8 :=
  ErdosSwarm.Erdos507.card_erdosSet (by norm_num) 8

example : (ErdosSwarm.Erdos507.erdosSet 11 8 : Set ℝ²) ⊆ Metric.closedBall 0 1 :=
  ErdosSwarm.Erdos507.erdosSet_subset (by norm_num) (by norm_num)

example : ¬ Collinear ℝ (ErdosSwarm.Erdos507.erdosSet 11 8 : Set ℝ²) :=
  ErdosSwarm.Erdos507.not_collinear_erdosSet (by norm_num) (by norm_num) (by norm_num)

example : (1 : ℝ) / 968 ≤ Erdos507.minTriangleArea (ErdosSwarm.Erdos507.erdosSet 11 8) := by
  have := ErdosSwarm.Erdos507.le_minTriangleArea_erdosSet (p := 11) (n := 8) (by norm_num)
    (by norm_num) (by norm_num)
  norm_num at this
  linarith

#print axioms ErdosSwarm.Results.erdos_507_variants_lower_erdos
#print axioms ErdosSwarm.Erdos507.lower_erdos

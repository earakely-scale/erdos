import ErdosSwarm

/-!
Fixture for Erdős #507, `erdos_507.variants.upper_trivial` (`α(n) ≪ 1/n`).
Run from the repository root with `lake env lean -DwarningAsError=true` on this file.
-/

open Asymptotics Filter
open scoped EuclideanGeometry

/-- The Results export has the verbatim FC type. -/
example : type_of% @_root_.Erdos507.erdos_507.variants.upper_trivial :=
  ErdosSwarm.Results.erdos_507_variants_upper_trivial

/-- The same statement, written out literally (`≪` is `IsBigO atTop`). -/
example : IsBigO atTop (Erdos507.α : ℕ → ℝ) (fun n : ℕ ↦ 1 / (n : ℝ)) :=
  ErdosSwarm.Results.erdos_507_variants_upper_trivial

/-- `α` and `minTriangleArea` are the FC definitions, unchanged. -/
example (n : ℕ) : Erdos507.α n = sSup (Erdos507.minTriangleArea '' { S : Finset ℝ² |
    S.card = n ∧ ↑S ⊆ Metric.closedBall (0 : ℝ²) 1 ∧ ¬ Collinear ℝ (S : Set ℝ²) }) := rfl

example (S : Finset ℝ²) : Erdos507.minTriangleArea S =
    sInf {abs (EuclideanGeometry.triangle_area (p 0) (p 1) (p 2)) |
      (p : Fin 3 → ℝ²) (_ : Function.Injective p) (_ : ∀ i, p i ∈ S)} := rfl

/-- The explicit bound behind it: `0 ≤ α n ≤ 16/n` for `n ≥ 8`. -/
example (n : ℕ) (hn : 8 ≤ n) : 0 ≤ Erdos507.α n ∧ Erdos507.α n ≤ 16 / n :=
  ⟨ErdosSwarm.Erdos507.α_nonneg n, ErdosSwarm.Erdos507.α_le n hn⟩

/-- Instances: `α 8 ≤ 2` and `α 1000 ≤ 2/125`. -/
example : Erdos507.α 8 ≤ 2 := by
  have := ErdosSwarm.Erdos507.α_le 8 le_rfl; norm_num at this; linarith

example : Erdos507.α 1000 ≤ 2 / 125 := by
  have := ErdosSwarm.Erdos507.α_le 1000 (by norm_num); norm_num at this; linarith

/-- The pigeonhole step: among more than `2(m + 1)` points of the unit disk, three distinct
ones span a triangle of area at most `4/m` (here `m = 10`, so `23` points suffice). -/
example (S : Finset ℝ²) (hS : (S : Set ℝ²) ⊆ Metric.closedBall 0 1) (hcard : S.card = 23) :
    Erdos507.minTriangleArea S ≤ 2 / 5 := by
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc, h⟩ :=
    ErdosSwarm.Erdos507.exists_small_triangle hS (m := 10) (by norm_num) (by omega)
  have := ErdosSwarm.Erdos507.minTriangleArea_le ha hb hc hab hac hbc
  norm_num at h
  linarith

/-- The area estimate: vertices within `w` horizontally and `2` vertically give area `≤ 2w`. -/
example (a b c : ℝ²) (ha0 : |a 0 - c 0| ≤ 1 / 10) (hb0 : |b 0 - c 0| ≤ 1 / 10)
    (ha1 : |a 1 - c 1| ≤ 2) (hb1 : |b 1 - c 1| ≤ 2) :
    |EuclideanGeometry.triangle_area a b c| ≤ 1 / 5 := by
  have := ErdosSwarm.Erdos507.abs_triangle_area_le a b c ha0 hb0 ha1 hb1
  linarith

/-- Points in one strip are less than `2/m` apart horizontally. -/
example (p q : ℝ²) (hp : p ∈ Metric.closedBall (0 : ℝ²) 1)
    (hq : q ∈ Metric.closedBall (0 : ℝ²) 1)
    (h : ErdosSwarm.Erdos507.strip 4 p = ErdosSwarm.Erdos507.strip 4 q) :
    |p 0 - q 0| ≤ 1 / 2 := by
  have := ErdosSwarm.Erdos507.abs_sub_le_of_strip_eq (by norm_num) hp hq h
  norm_num at this
  linarith

#print axioms ErdosSwarm.Results.erdos_507_variants_upper_trivial
#print axioms ErdosSwarm.Erdos507.upper_trivial

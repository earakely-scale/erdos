import ErdosSwarm

/-! Root-import checks for the sharp four-point Heilbronn bound in the unit disk. -/

open EuclideanGeometry ErdosSwarm.Erdos507
open scoped EuclideanGeometry

-- The arbitrary first point is the common vertex of all three candidate triangles.
example (a b c d : ℝ²) {D : ℝ} (hD : Metric.diam ({a, b, c, d} : Set ℝ²) ≤ D) :
    |triangle_area b c a| ≤ D ^ 2 / 4 ∨ |triangle_area c d a| ≤ D ^ 2 / 4 ∨
      |triangle_area d b a| ≤ D ^ 2 / 4 :=
  small_triangle_of_four a b c d hD

-- Translation and scaling of the disk give the bound R².
example {S : Finset ℝ²} (hcard : 4 ≤ S.card) {o : ℝ²} {R : ℝ} (hR : 0 ≤ R)
    (hS : (S : Set ℝ²) ⊆ Metric.closedBall o R) : _root_.Erdos507.minTriangleArea S ≤ R ^ 2 := by
  have h := pow_le_pow_left₀ Metric.diam_nonneg (Metric.diam_le_of_subset_closedBall hR hS) 2
  nlinarith only [h, minTriangleArea_le_diam_sq_div_four hcard]

example : ∀ n ≥ 4, _root_.Erdos507.α n ≤ 1 := fun _ hn => α_le_one_of_four_le hn

example : _root_.Erdos507.α 4 = 1 := α_four

example : squareVertex = ![!₂[1, 0], !₂[0, 1], !₂[-1, 0], !₂[0, -1]] := rfl

example : inscribedSquare.card = 4 ∧
    (inscribedSquare : Set ℝ²) ⊆ Metric.closedBall 0 1 ∧
    ¬ Collinear ℝ (inscribedSquare : Set ℝ²) :=
  ⟨card_inscribedSquare, inscribedSquare_subset_disk, not_collinear_inscribedSquare⟩

example : _root_.Erdos507.minTriangleArea inscribedSquare = 1 := minTriangleArea_inscribedSquare

example : Metric.diam (inscribedSquare : Set ℝ²) = 2 := by
  apply le_antisymm
  · simpa using Metric.diam_le_of_subset_closedBall zero_le_one inscribedSquare_subset_disk
  · have hm (i : Fin 4) : squareVertex i ∈ inscribedSquare :=
      Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    have h := Metric.dist_le_diam_of_mem inscribedSquare.finite_toSet.isBounded (hm 0) (hm 2)
    simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, squareVertex, Real.dist_eq] at h
    linarith

example {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    |triangle_area (squareVertex i) (squareVertex j) (squareVertex k)| = 1 :=
  squareVertex_area hij hik hjk

#print axioms ErdosSwarm.Erdos507.small_triangle_of_four
#print axioms ErdosSwarm.Erdos507.minTriangleArea_le_diam_sq_div_four
#print axioms ErdosSwarm.Erdos507.minTriangleArea_inscribedSquare
#print axioms ErdosSwarm.Erdos507.α_le_one_of_four_le
#print axioms ErdosSwarm.Erdos507.α_four

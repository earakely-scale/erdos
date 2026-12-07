import ErdosSwarm.Erdos507Upper

/-!
# Four points in the Heilbronn triangle problem

Fix one of four points of diameter at most `D`. Two of the three cyclic signed triangle
areas at that vertex have the same weak sign. Their sum is half the oriented area of a
parallelogram with both sides of length at most `D`. One of the triangles therefore has
unsigned area at most `D² / 4`. An inscribed square attains the bound in the unit disk.
-/

open EuclideanGeometry
open scoped EuclideanGeometry
open _root_.Erdos507

namespace ErdosSwarm.Erdos507

private lemma abs_add_triangle_area_le (a b c d : ℝ²) :
    |triangle_area b c a + triangle_area c d a| ≤ dist b d * dist c a / 2 := by
  have heq : triangle_area b c a + triangle_area c d a =
      positiveOrientation.areaForm (b - d) (c - a) / 2 := by
    simp only [triangle_area, vsub_eq_sub]
    rw [positiveOrientation.areaForm_swap (c - a) (d - a),
      show b - d = (b - a) - (d - a) by abel,
      map_sub positiveOrientation.areaForm (b - a) (d - a), LinearMap.sub_apply]
    ring
  rw [heq, abs_div, abs_two, dist_eq_norm, dist_eq_norm]
  exact div_le_div_of_nonneg_right (positiveOrientation.abs_areaForm_le _ _) (by norm_num)

private lemma small_of_pair_sums {x y z t : ℝ}
    (hxy : |x + y| ≤ 2 * t) (hyz : |y + z| ≤ 2 * t) (hzx : |z + x| ≤ 2 * t) :
    |x| ≤ t ∨ |y| ≤ t ∨ |z| ≤ t := by
  rw [abs_le] at hxy hyz hzx
  by_contra! h
  rcases lt_abs.mp h.1 with hx | hx <;> rcases lt_abs.mp h.2.1 with hy | hy <;>
    rcases lt_abs.mp h.2.2 with hz | hz <;> linarith

/-- For any chosen vertex of four points of diameter at most `D`, some triangle
incident to it has unsigned area at most `D² / 4`. The points may coincide. -/
theorem small_triangle_of_four (a b c d : ℝ²) {D : ℝ}
    (hD : Metric.diam ({a, b, c, d} : Set ℝ²) ≤ D) :
    |triangle_area b c a| ≤ D ^ 2 / 4 ∨ |triangle_area c d a| ≤ D ^ 2 / 4 ∨
      |triangle_area d b a| ≤ D ^ 2 / 4 := by
  let S : Set ℝ² := {a, b, c, d}
  have hfin : S.Finite := by simp [S]
  have hdist {p q : ℝ²} (hp : p ∈ S) (hq : q ∈ S) : dist p q ≤ D :=
    (Metric.dist_le_diam_of_mem hfin.isBounded hp hq).trans hD
  have hpair {p q r : ℝ²} (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S) :
      |triangle_area p q a + triangle_area q r a| ≤ 2 * (D ^ 2 / 4) := by
    calc
      _ ≤ dist p r * dist q a / 2 := abs_add_triangle_area_le a p q r
      _ ≤ D * D / 2 := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul (hdist hp hr) (hdist hq (by simp [S])) dist_nonneg
            (Metric.diam_nonneg.trans hD)) (by norm_num)
      _ = _ := by ring
  apply small_of_pair_sums <;> apply hpair <;> simp [S]

/-- The four-point estimate applies to the minimum triangle area of any larger finite set. -/
theorem minTriangleArea_le_diam_sq_div_four {S : Finset ℝ²} (hcard : 4 ≤ S.card) :
    minTriangleArea S ≤ Metric.diam (S : Set ℝ²) ^ 2 / 4 := by
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hac, had, hbc, hbd, hcd⟩ :=
    Finset.three_lt_card.mp hcard
  have hsub : ({a, b, c, d} : Set ℝ²) ⊆ S := by
    simp [Set.insert_subset_iff, ha, hb, hc, hd]
  rcases small_triangle_of_four a b c d (Metric.diam_mono hsub S.finite_toSet.isBounded) with
    h | h | h
  · exact (minTriangleArea_le hb hc ha hbc hab.symm hac.symm).trans h
  · exact (minTriangleArea_le hc hd ha hcd hac.symm had.symm).trans h
  · exact (minTriangleArea_le hd hb ha hbd.symm had.symm hab.symm).trans h

/-- The diameter bound gives minimum area at most one for four or more points of the unit disk. -/
theorem minTriangleArea_le_one {S : Finset ℝ²} (hcard : 4 ≤ S.card)
    (hS : (S : Set ℝ²) ⊆ Metric.closedBall 0 1) : minTriangleArea S ≤ 1 := by
  have hd : Metric.diam (S : Set ℝ²) ≤ 2 := by
    simpa using Metric.diam_le_of_subset_closedBall zero_le_one hS
  have hsq := pow_le_pow_left₀ Metric.diam_nonneg hd 2
  linarith [minTriangleArea_le_diam_sq_div_four hcard]

/-- The four-point upper bound holds at every larger cardinality. -/
theorem α_le_one_of_four_le {n : ℕ} (hn : 4 ≤ n) : α n ≤ 1 := by
  apply Real.sSup_le _ zero_le_one
  rintro x ⟨S, ⟨hcard, hS, -⟩, rfl⟩
  exact minTriangleArea_le_one (hcard.symm ▸ hn) hS

/-- The four cardinal points of the unit circle, in counterclockwise order. -/
noncomputable def squareVertex : Fin 4 → ℝ² :=
  ![!₂[1, 0], !₂[0, 1], !₂[-1, 0], !₂[0, -1]]

/-- The inscribed square attaining the four-point Heilbronn value. -/
noncomputable def inscribedSquare : Finset ℝ² := Finset.univ.image squareVertex

private lemma squareVertex_injective : Function.Injective squareVertex := by
  intro i j h
  have hx := congrArg (fun p : ℝ² => p 0) h
  have hy := congrArg (fun p : ℝ² => p 1) h
  fin_cases i <;> fin_cases j <;> norm_num [squareVertex] at *

private lemma squareVertex_mem (i : Fin 4) : squareVertex i ∈ inscribedSquare :=
  Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

/-- The square has four distinct vertices. -/
theorem card_inscribedSquare : inscribedSquare.card = 4 := by
  rw [inscribedSquare, Finset.card_image_of_injective _ squareVertex_injective]
  simp

/-- All four vertices lie in the closed unit disk. -/
theorem inscribedSquare_subset_disk :
    (inscribedSquare : Set ℝ²) ⊆ Metric.closedBall 0 1 := by
  intro p hp
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
  fin_cases i <;> norm_num [squareVertex, Fin.sum_univ_two]

/-- The top vertex is off the horizontal diagonal. -/
theorem not_collinear_inscribedSquare : ¬ Collinear ℝ (inscribedSquare : Set ℝ²) := by
  intro h
  have hline := h.mem_affineSpan_of_mem_of_ne (squareVertex_mem 0) (squareVertex_mem 2)
    (squareVertex_mem 1) (squareVertex_injective.ne (by decide))
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hline
  rw [AffineMap.lineMap_apply_module] at hr
  have hy := congrArg (fun p : ℝ² => p 1) hr
  change (1 - r) * 0 + r * 0 = 1 at hy
  linarith

/-- Each ordered triple of distinct square vertices has unsigned area one. -/
theorem squareVertex_area {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    |triangle_area (squareVertex i) (squareVertex j) (squareVertex k)| = 1 := by
  rw [triangle_area_eq_det, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons,
    Matrix.tail_cons, Matrix.head_fin_const]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | contradiction | norm_num [squareVertex]

/-- The set of areas in the defining infimum is the singleton `{1}`. -/
theorem minTriangleArea_inscribedSquare : minTriangleArea inscribedSquare = 1 := by
  unfold minTriangleArea
  refine (congrArg sInf ?_).trans (csInf_singleton (1 : ℝ))
  apply Set.eq_singleton_iff_nonempty_unique_mem.mpr
  constructor
  · let f : Fin 3 → ℝ² := squareVertex ∘ Fin.castSucc
    exact ⟨_, f, squareVertex_injective.comp (Fin.castSucc_injective _),
      fun i => squareVertex_mem i.castSucc, rfl⟩
  · rintro _ ⟨p, hp, hmem, rfl⟩
    have hex (i : Fin 3) : ∃ j : Fin 4, squareVertex j = p i :=
      let ⟨j, _, hj⟩ := Finset.mem_image.mp (hmem i)
      ⟨j, hj⟩
    choose j hj using hex
    have hinj : Function.Injective j := fun i k hik =>
      hp ((hj i).symm.trans ((congrArg squareVertex hik).trans (hj k)))
    rw [← hj 0, ← hj 1, ← hj 2]
    exact squareVertex_area (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide))

/-- The sharp four-point Heilbronn value in the closed unit disk. -/
theorem α_four : α 4 = 1 := by
  apply le_antisymm (α_le_one_of_four_le le_rfl)
  rw [← minTriangleArea_inscribedSquare]
  apply le_csSup
  · refine ⟨1, ?_⟩
    rintro _ ⟨S, ⟨hcard, hS, -⟩, rfl⟩
    exact minTriangleArea_le_one hcard.ge hS
  · exact ⟨inscribedSquare,
      ⟨card_inscribedSquare, inscribedSquare_subset_disk, not_collinear_inscribedSquare⟩, rfl⟩

end ErdosSwarm.Erdos507

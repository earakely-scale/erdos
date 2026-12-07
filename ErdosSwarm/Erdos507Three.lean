import ErdosSwarm.Erdos507Lower

/-!
# Erdős #507: the sharp three-point value `α(3) = 3√3/4`

For three points `a, b, c` of the plane, Weitzenböck's inequality
`4√3 |area(a, b, c)| ≤ |a - b|² + |b - c|² + |c - a|²` holds, and the sum of the squared sides
equals `3(|a|² + |b|² + |c|²) - |a + b + c|²`. In the closed unit disk this sum is at most `9`, so
every triangle there has area at most `9 / (4√3) = 3√3/4`
(`abs_triangle_area_le_of_mem_closedBall`). The equilateral triangle with vertices `(1, 0)` and
`(-1/2, ±√3/2)` attains it, so `α 3 = 3√3/4` (`α_three`) for the Formal Conjectures `α`.
-/

open scoped EuclideanGeometry

open _root_.Erdos507

namespace ErdosSwarm.Erdos507

/-- The squared norm of a point of `ℝ²` in coordinates. -/
lemma norm_sq_eq (p : ℝ²) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- The squared distance in `ℝ²` in coordinates. -/
lemma dist_sq_eq (p q : ℝ²) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_eq]
  simp

/-- Weitzenböck's inequality: `4√3 |area(a, b, c)| ≤ |a - b|² + |b - c|² + |c - a|²`. -/
lemma four_mul_sqrt_three_mul_abs_triangle_area_le (a b c : ℝ²) :
    4 * Real.sqrt 3 * |EuclideanGeometry.triangle_area a b c| ≤
      dist a b ^ 2 + dist b c ^ 2 + dist c a ^ 2 := by
  rw [triangle_area_eq, dist_sq_eq, dist_sq_eq, dist_sq_eq, abs_div, abs_two]
  set s := Real.sqrt 3 with hs_def
  have hs : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg 3
  set u0 := a 0 - c 0
  set u1 := a 1 - c 1
  set v0 := b 0 - c 0
  set v1 := b 1 - c 1
  set D := u0 * v1 - v0 * u1 with hD
  have hab0 : a 0 - b 0 = u0 - v0 := by ring
  have hab1 : a 1 - b 1 = u1 - v1 := by ring
  have hca0 : c 0 - a 0 = -u0 := by ring
  have hca1 : c 1 - a 1 = -u1 := by ring
  rw [hab0, hab1, hca0, hca1]
  have hplus : (u0 - v0 / 2 + s * v1 / 2) ^ 2 + (u1 - s * v0 / 2 - v1 / 2) ^ 2 =
      u0 ^ 2 + u1 ^ 2 + v0 ^ 2 + v1 ^ 2 - u0 * v0 - u1 * v1 + s * D := by
    rw [hD]; linear_combination (v0 ^ 2 + v1 ^ 2) / 4 * hs
  have hminus : (u0 - v0 / 2 - s * v1 / 2) ^ 2 + (u1 + s * v0 / 2 - v1 / 2) ^ 2 =
      u0 ^ 2 + u1 ^ 2 + v0 ^ 2 + v1 ^ 2 - u0 * v0 - u1 * v1 - s * D := by
    rw [hD]; linear_combination (v0 ^ 2 + v1 ^ 2) / 4 * hs
  have h1 := add_nonneg (sq_nonneg (u0 - v0 / 2 + s * v1 / 2)) (sq_nonneg (u1 - s * v0 / 2 - v1 / 2))
  have h2 := add_nonneg (sq_nonneg (u0 - v0 / 2 - s * v1 / 2)) (sq_nonneg (u1 + s * v0 / 2 - v1 / 2))
  have key : s * |D| ≤ u0 ^ 2 + u1 ^ 2 + v0 ^ 2 + v1 ^ 2 - u0 * v0 - u1 * v1 := by
    rcases abs_cases D with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith
  have : 4 * s * (|D| / 2) = 2 * (s * |D|) := by ring
  rw [this]
  nlinarith [key]

/-- The sum of the squared sides is `3(|a|² + |b|² + |c|²) - |a + b + c|²`. -/
lemma sum_dist_sq_eq (a b c : ℝ²) :
    dist a b ^ 2 + dist b c ^ 2 + dist c a ^ 2 =
      3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) - ‖a + b + c‖ ^ 2 := by
  rw [dist_sq_eq, dist_sq_eq, dist_sq_eq, norm_sq_eq, norm_sq_eq, norm_sq_eq, norm_sq_eq]
  simp only [PiLp.add_apply]
  ring

/-- Every triangle in the closed unit disk has area at most `3√3/4`. -/
lemma abs_triangle_area_le_of_mem_closedBall {a b c : ℝ²}
    (ha : a ∈ Metric.closedBall (0 : ℝ²) 1) (hb : b ∈ Metric.closedBall (0 : ℝ²) 1)
    (hc : c ∈ Metric.closedBall (0 : ℝ²) 1) :
    |EuclideanGeometry.triangle_area a b c| ≤ 3 * Real.sqrt 3 / 4 := by
  rw [mem_closedBall_zero_iff] at ha hb hc
  have ha2 : ‖a‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg a]
  have hb2 : ‖b‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg b]
  have hc2 : ‖c‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg c]
  have hW := four_mul_sqrt_three_mul_abs_triangle_area_le a b c
  rw [sum_dist_sq_eq] at hW
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 3 := by positivity
  have h9 : Real.sqrt 3 * (4 * |EuclideanGeometry.triangle_area a b c|) ≤
      Real.sqrt 3 * (3 * Real.sqrt 3) := by
    nlinarith [sq_nonneg ‖a + b + c‖]
  have := le_of_mul_le_mul_left h9 hs0
  linarith

/-- Among three points of the unit disk, `minTriangleArea` is at most `3√3/4`. -/
lemma minTriangleArea_le_of_card_eq_three {S : Finset ℝ²}
    (hS : (S : Set ℝ²) ⊆ Metric.closedBall 0 1) (h3 : S.card = 3) :
    minTriangleArea S ≤ 3 * Real.sqrt 3 / 4 := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 h3
  refine (minTriangleArea_le (by simp) (by simp) (by simp) hab hac hbc).trans ?_
  exact abs_triangle_area_le_of_mem_closedBall (hS (by simp)) (hS (by simp)) (hS (by simp))

/-- `α 3 ≤ 3√3/4`. -/
lemma α_three_le : α 3 ≤ 3 * Real.sqrt 3 / 4 := by
  apply Real.sSup_le _ (by positivity)
  rintro x ⟨S, ⟨hcard, hS, -⟩, rfl⟩
  exact minTriangleArea_le_of_card_eq_three hS hcard

/-- The vertex `(1, 0)` of the equilateral witness. -/
noncomputable def eqv₀ : ℝ² := !₂[1, 0]

/-- The vertex `(-1/2, √3/2)` of the equilateral witness. -/
noncomputable def eqv₁ : ℝ² := !₂[-1 / 2, Real.sqrt 3 / 2]

/-- The vertex `(-1/2, -√3/2)` of the equilateral witness. -/
noncomputable def eqv₂ : ℝ² := !₂[-1 / 2, -(Real.sqrt 3 / 2)]

@[simp] lemma eqv₀_zero : eqv₀ 0 = 1 := rfl
@[simp] lemma eqv₀_one : eqv₀ 1 = 0 := rfl
@[simp] lemma eqv₁_zero : eqv₁ 0 = -1 / 2 := rfl
@[simp] lemma eqv₁_one : eqv₁ 1 = Real.sqrt 3 / 2 := rfl
@[simp] lemma eqv₂_zero : eqv₂ 0 = -1 / 2 := rfl
@[simp] lemma eqv₂_one : eqv₂ 1 = -(Real.sqrt 3 / 2) := rfl

/-- The equilateral witness: the three vertices as a `Finset`. -/
noncomputable def equilateral : Finset ℝ² := {eqv₀, eqv₁, eqv₂}

lemma eqv₀_ne_eqv₁ : eqv₀ ≠ eqv₁ := fun h ↦ by
  have := congrArg (fun p : ℝ² ↦ p 0) h
  norm_num at this

lemma eqv₀_ne_eqv₂ : eqv₀ ≠ eqv₂ := fun h ↦ by
  have := congrArg (fun p : ℝ² ↦ p 0) h
  norm_num at this

lemma eqv₁_ne_eqv₂ : eqv₁ ≠ eqv₂ := fun h ↦ by
  have := congrArg (fun p : ℝ² ↦ p 1) h
  have hs : 0 < Real.sqrt 3 := by positivity
  simp only [eqv₁_one, eqv₂_one] at this
  linarith

lemma card_equilateral : equilateral.card = 3 :=
  Finset.card_eq_three.2 ⟨eqv₀, eqv₁, eqv₂, eqv₀_ne_eqv₁, eqv₀_ne_eqv₂, eqv₁_ne_eqv₂, rfl⟩

/-- All three vertices lie on the unit circle. -/
lemma equilateral_subset_closedBall :
    (equilateral : Set ℝ²) ⊆ Metric.closedBall (0 : ℝ²) 1 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  intro p hp
  rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg p), norm_sq_eq]
  simp only [equilateral, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl <;> simp <;> nlinarith

/-- The equilateral witness has signed area `3√3/4`. -/
lemma triangle_area_equilateral :
    EuclideanGeometry.triangle_area eqv₀ eqv₁ eqv₂ = 3 * Real.sqrt 3 / 4 := by
  rw [triangle_area_eq]
  simp
  ring

lemma not_collinear_equilateral : ¬ Collinear ℝ (equilateral : Set ℝ²) := by
  intro h
  simp only [equilateral, Finset.coe_insert, Finset.coe_singleton] at h
  have := triangle_area_eq_zero_of_collinear h (a := eqv₀) (b := eqv₁) (c := eqv₂)
    (by simp) (by simp) (by simp)
  rw [triangle_area_equilateral] at this
  have hs : 0 < Real.sqrt 3 := by positivity
  linarith

/-- Any three distinct vertices of the equilateral witness, in any order, span area
`3√3/4` up to sign. -/
lemma abs_triangle_area_of_mem_equilateral {x y z : ℝ²} (hx : x ∈ equilateral)
    (hy : y ∈ equilateral) (hz : z ∈ equilateral) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    |EuclideanGeometry.triangle_area x y z| = 3 * Real.sqrt 3 / 4 := by
  have hs : 0 < Real.sqrt 3 := by positivity
  simp only [equilateral, Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hxy
    | exact absurd rfl hxz
    | exact absurd rfl hyz
    | (rw [triangle_area_eq, abs_eq (by positivity)]
       simp only [eqv₀_zero, eqv₀_one, eqv₁_zero, eqv₁_one, eqv₂_zero, eqv₂_one]
       first | (left; ring1) | (right; ring1))

/-- The equilateral witness has `minTriangleArea = 3√3/4`. -/
lemma minTriangleArea_equilateral : minTriangleArea equilateral = 3 * Real.sqrt 3 / 4 := by
  refine le_antisymm
    (minTriangleArea_le_of_card_eq_three equilateral_subset_closedBall card_equilateral) ?_
  apply le_csInf
  · refine ⟨_, ![eqv₀, eqv₁, eqv₂], ?_, ?_, rfl⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp_all [eqv₀_ne_eqv₁, eqv₀_ne_eqv₂, eqv₁_ne_eqv₂, eqv₀_ne_eqv₁.symm,
          eqv₀_ne_eqv₂.symm, eqv₁_ne_eqv₂.symm]
    · intro i
      fin_cases i <;> simp [equilateral]
  · rintro x ⟨p, hinj, hmem, rfl⟩
    exact (abs_triangle_area_of_mem_equilateral (hmem 0) (hmem 1) (hmem 2)
      (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide))).ge

/-- `3√3/4 ≤ α 3`, from the equilateral witness. -/
lemma le_α_three : 3 * Real.sqrt 3 / 4 ≤ α 3 := by
  rw [← minTriangleArea_equilateral]
  apply le_csSup
  · refine ⟨3 * Real.sqrt 3 / 4, ?_⟩
    rintro x ⟨S, ⟨hcard, hS, -⟩, rfl⟩
    exact minTriangleArea_le_of_card_eq_three hS hcard
  · exact ⟨equilateral, ⟨card_equilateral, equilateral_subset_closedBall,
      not_collinear_equilateral⟩, rfl⟩

/-- Erdős #507, the sharp three-point value: `α 3 = 3√3/4`. -/
theorem α_three : α 3 = 3 * Real.sqrt 3 / 4 :=
  le_antisymm α_three_le le_α_three

end ErdosSwarm.Erdos507

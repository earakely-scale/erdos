import FormalConjectures.ErdosProblems.«232»

/-!
# Erdős Problem 232: the triangle bound `m₁ ≤ 1/3`

FC `erdos_232` asks for `m₁ ≤ 1/4`, where `m₁` is the supremum of the upper densities of
null-measurable planar sets avoiding unit distances (proved by Ambrus–Csiszárik–Matolcsi–Varga–
Zsámboki). This module proves the classical elementary bound `m₁ ≤ 1/3`, as a partial result.

If `A` avoids unit distances and `0, u, v` are the vertices of a unit equilateral triangle, then
the translates `{x | x + w ∈ A ∩ B_R}` for `w ∈ {0, u, v}` are pairwise disjoint (two common
points would give two points of `A` at distance `1`) and lie in `B_{R+1}`. Hence
`3 λ(A ∩ B_R) ≤ λ(B_{R+1})` (`three_mul_volume_le`), so `ballDensity A R ≤ (1/3)((R+1)/R)²`
(`ballDensity_le`), the upper density is at most `1/3` (`upperDensity_le_third`) and
`m₁ ≤ 1/3` (`m₁_le_third`). All definitions are FC's `Erdos232.ballDensity`,
`Erdos232.upperDensity`, `Erdos232.m₁` and `Erdos214.UnitDistanceAvoiding`.
-/

open MeasureTheory Filter Topology Metric

namespace ErdosSwarm.Erdos232

local notation "P" => EuclideanSpace ℝ (Fin 2)

/-- The translate `{x | x + w ∈ S}`. -/
def shift (S : Set P) (w : P) : Set P := (fun x => x + w) ⁻¹' S

lemma volume_shift (S : Set P) (w : P) : volume (shift S w) = volume S :=
  measure_preimage_add_right volume w S

lemma nullMeasurableSet_shift {S : Set P} (hS : NullMeasurableSet S volume) (w : P) :
    NullMeasurableSet (shift S w) volume :=
  hS.preimage (measurePreserving_add_right volume w).quasiMeasurePreserving

lemma shift_subset_ball {S : Set P} {R : ℝ} (hS : S ⊆ ball 0 R) {w : P} (hw : ‖w‖ ≤ 1) :
    shift S w ⊆ ball 0 (R + 1) := by
  intro x hx
  have h := hS hx
  rw [mem_ball_zero_iff] at h ⊢
  calc ‖x‖ = ‖(x + w) - w‖ := by rw [add_sub_cancel_right]
    _ ≤ ‖x + w‖ + ‖w‖ := norm_sub_le _ _
    _ < R + 1 := by linarith

lemma disjoint_shift {A : Set P} (hA : Erdos214.UnitDistanceAvoiding A) {S : Set P} (hS : S ⊆ A)
    {a b : P} (hab : ‖a - b‖ = 1) : Disjoint (shift S a) (shift S b) := by
  rw [Set.disjoint_left]
  intro x hxa hxb
  apply hA _ (hS hxa) _ (hS hxb)
  rw [dist_eq_norm, add_sub_add_left_eq_sub, hab]

/-- The third vertex of a unit equilateral triangle with vertices `0`, `e₀`. -/
noncomputable def u : P := EuclideanSpace.single 0 1
noncomputable def v : P := !₂[1 / 2, Real.sqrt 3 / 2]

lemma norm_sq_eq (x : P) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [sq_abs]

lemma norm_eq_one_of_sq {x : P} (h : x 0 ^ 2 + x 1 ^ 2 = 1) : ‖x‖ = 1 := by
  have h2 := norm_sq_eq x
  rw [h] at h2
  nlinarith [norm_nonneg x]

lemma norm_u : ‖u‖ = 1 := norm_eq_one_of_sq (by simp [u])

lemma norm_v : ‖v‖ = 1 := norm_eq_one_of_sq (by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp [v]; nlinarith)

lemma norm_u_sub_v : ‖u - v‖ = 1 := norm_eq_one_of_sq (by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp [u, v]; nlinarith)

/-- Three disjoint translates of `A ∩ B_R` lie in `B_{R+1}`. -/
lemma three_mul_volume_le {A : Set P} (hA : NullMeasurableSet A volume)
    (hfree : Erdos214.UnitDistanceAvoiding A) (R : ℝ) :
    3 * volume (A ∩ ball 0 R) ≤ volume (ball (0 : P) (R + 1)) := by
  set S := A ∩ ball (0 : P) R
  have hSm : NullMeasurableSet S volume := hA.inter measurableSet_ball.nullMeasurableSet
  have hSA : S ⊆ A := Set.inter_subset_left
  have hSB : S ⊆ ball 0 R := Set.inter_subset_right
  have h0u : ‖(0 : P) - u‖ = 1 := by rw [zero_sub, norm_neg, norm_u]
  have h0v : ‖(0 : P) - v‖ = 1 := by rw [zero_sub, norm_neg, norm_v]
  have d1 : Disjoint (shift S 0 ∪ shift S u) (shift S v) :=
    Disjoint.union_left (disjoint_shift hfree hSA h0v) (disjoint_shift hfree hSA norm_u_sub_v)
  have hsub : shift S 0 ∪ shift S u ∪ shift S v ⊆ ball 0 (R + 1) :=
    Set.union_subset (Set.union_subset (shift_subset_ball hSB (by simp))
      (shift_subset_ball hSB norm_u.le)) (shift_subset_ball hSB norm_v.le)
  calc 3 * volume S = volume (shift S 0) + volume (shift S u) + volume (shift S v) := by
        rw [volume_shift, volume_shift, volume_shift]; ring
    _ = volume (shift S 0 ∪ shift S u ∪ shift S v) := by
        rw [measure_union₀ (nullMeasurableSet_shift hSm v) d1.aedisjoint,
          measure_union₀ (nullMeasurableSet_shift hSm u)
            (disjoint_shift hfree hSA h0u).aedisjoint]
    _ ≤ volume (ball (0 : P) (R + 1)) := measure_mono hsub

lemma ballDensity_nonneg (A : Set P) (R : ℝ) : 0 ≤ Erdos232.ballDensity A R :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

lemma volume_ball_toReal {r : ℝ} (hr : 0 ≤ r) :
    (volume (ball (0 : P) r)).toReal = r ^ 2 * (volume (ball (0 : P) 1)).toReal := by
  rw [Measure.addHaar_ball _ _ hr, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]

lemma ballDensity_le {A : Set P} (hA : NullMeasurableSet A volume)
    (hfree : Erdos214.UnitDistanceAvoiding A) {R : ℝ} (hR : 0 < R) :
    Erdos232.ballDensity A R ≤ (1 / 3) * ((R + 1) / R) ^ 2 := by
  have hc : 0 < (volume (ball (0 : P) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have h := ENNReal.toReal_mono measure_ball_lt_top.ne (three_mul_volume_le hA hfree R)
  rw [ENNReal.toReal_mul, volume_ball_toReal (by linarith)] at h
  simp only [ENNReal.toReal_ofNat] at h
  unfold Erdos232.ballDensity
  rw [volume_ball_toReal hR.le, div_le_iff₀ (by positivity)]
  have e : 1 / 3 * ((R + 1) / R) ^ 2 * (R ^ 2 * (volume (ball (0 : P) 1)).toReal) =
      (R + 1) ^ 2 * (volume (ball (0 : P) 1)).toReal / 3 := by
    field_simp
  rw [e]
  linarith

/-- A unit-distance-avoiding measurable planar set has upper density at most `1/3`. -/
theorem upperDensity_le_third {A : Set P} (hA : NullMeasurableSet A volume)
    (hfree : Erdos214.UnitDistanceAvoiding A) : Erdos232.upperDensity A ≤ 1 / 3 := by
  have ht : Tendsto (fun R : ℝ => (1 / 3) * ((R + 1) / R) ^ 2) atTop (𝓝 (1 / 3)) := by
    have h1 : Tendsto (fun R : ℝ => 1 + R⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_inv_atTop_zero : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0)).const_add 1
    have h2 : Tendsto (fun R : ℝ => (1 / 3 : ℝ) * (1 + R⁻¹) ^ 2) atTop (𝓝 ((1 / 3) * 1 ^ 2)) :=
      tendsto_const_nhds.mul (h1.pow 2)
    simp only [one_pow, mul_one] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    simp only [add_div, div_self hR.ne', one_div]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  refine Filter.limsup_le_of_le (isCoboundedUnder_le_of_le atTop (ballDensity_nonneg A)) ?_
  have hlt : (1 : ℝ) / 3 < 1 / 3 + ε := by linarith
  filter_upwards [eventually_gt_atTop (0 : ℝ), ht.eventually (gt_mem_nhds hlt)] with R hR hR'
  exact (ballDensity_le hA hfree hR).trans hR'.le

/-- Partial result toward FC `erdos_232` (`m₁ ≤ 1/4`): `m₁ ≤ 1/3`. -/
theorem m₁_le_third : Erdos232.m₁ ≤ 1 / 3 := by
  refine csSup_le ⟨_, ∅, nullMeasurableSet_empty, fun x hx => hx.elim, rfl⟩ ?_
  rintro d ⟨A, hA, hfree, rfl⟩
  exact upperDensity_le_third hA hfree

end ErdosSwarm.Erdos232

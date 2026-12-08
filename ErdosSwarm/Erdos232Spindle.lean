import ErdosSwarm.Erdos232Third

/-!
# Erdős Problem 232: the Moser spindle bound `m₁ ≤ 2/7`

FC `erdos_232` asks for `m₁ ≤ 1/4` (proved by Ambrus–Csiszárik–Matolcsi–Varga–Zsámboki). This is
the classical elementary bound via the Moser spindle: seven points `p₀, …, p₆` in the plane whose
unit-distance graph has independence number `2`. If `A` avoids unit distances, then every `x`
lies in at most two of the seven translates `{x | x + pᵢ ∈ A ∩ B_R}`, and all of them lie in
`B_{R+2}`. Integrating gives `7 λ(A ∩ B_R) ≤ 2 λ(B_{R+2})`.

The spindle (coordinates scaled by `12`, with `a = √3`, `b = √11`): the origin, the rhombus
`u = (6a, 6)`, `w = (6a, -6)`, `u + w = (12a, 0)` of two unit equilateral triangles, and its image
`(5a - b, ab + 5)`, `(5a + b, ab - 5)`, `(10a, 2ab)` under the rotation with
`cos θ = 5/6`, `sin θ = √11/6`, which moves `u + w` by exactly `1`.

Main results: `seven_mul_volume_le` (`7 λ(A ∩ B_R) ≤ 2 λ(B_{R+2})`),
`upperDensity_le_two_sevenths` and `m₁_le_two_sevenths`, over FC's `Erdos232.ballDensity`,
`Erdos232.upperDensity`, `Erdos232.m₁` and `Erdos214.UnitDistanceAvoiding`. The density step
`upperDensity_le_of_mul_le` (`k λ(A ∩ B_R) ≤ m λ(B_{R+c})` for all `R > 0` gives
`upperDensity A ≤ m/k`) is stated for general `k, m, c`. The independence number of the spindle
graph (`Spindle.card_le_two_of_indep`) is checked by `decide +kernel` over all subsets of `Fin 7`.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

namespace ErdosSwarm.Erdos232

local notation "P" => EuclideanSpace ℝ (Fin 2)

lemma shift_subset_ball_of_norm_le {S : Set P} {R c : ℝ} (hS : S ⊆ ball 0 R) {w : P}
    (hw : ‖w‖ ≤ c) : shift S w ⊆ ball 0 (R + c) := by
  intro x hx
  have h := hS hx
  rw [mem_ball_zero_iff] at h ⊢
  calc ‖x‖ = ‖(x + w) - w‖ := by rw [add_sub_cancel_right]
    _ ≤ ‖x + w‖ + ‖w‖ := norm_sub_le _ _
    _ < R + c := by linarith

/-- The general density step: `k λ(A ∩ B_R) ≤ m λ(B_{R+c})` gives
`ballDensity A R ≤ (m/k) ((R+c)/R)²`. -/
lemma ballDensity_le_of_mul_le {A : Set P} {k m c : ℝ} (hk : 0 < k) (hc : 0 ≤ c)
    (h : ∀ R, 0 < R →
      k * (volume (A ∩ ball 0 R)).toReal ≤ m * (volume (ball (0 : P) (R + c))).toReal)
    {R : ℝ} (hR : 0 < R) : Erdos232.ballDensity A R ≤ (m / k) * ((R + c) / R) ^ 2 := by
  have hc1 : 0 < (volume (ball (0 : P) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have h1 := h R hR
  rw [volume_ball_toReal (by linarith)] at h1
  unfold Erdos232.ballDensity
  rw [volume_ball_toReal hR.le, div_le_iff₀ (by positivity)]
  have e : m / k * ((R + c) / R) ^ 2 * (R ^ 2 * (volume (ball (0 : P) 1)).toReal) =
      m * ((R + c) ^ 2 * (volume (ball (0 : P) 1)).toReal) / k := by
    field_simp
  rw [e, le_div_iff₀ hk]
  linarith

/-- The general density bound: `k λ(A ∩ B_R) ≤ m λ(B_{R+c})` for all `R > 0` gives
`upperDensity A ≤ m/k`. -/
theorem upperDensity_le_of_mul_le {A : Set P} {k m c : ℝ} (hk : 0 < k) (hc : 0 ≤ c)
    (h : ∀ R, 0 < R →
      k * (volume (A ∩ ball 0 R)).toReal ≤ m * (volume (ball (0 : P) (R + c))).toReal) :
    Erdos232.upperDensity A ≤ m / k := by
  have ht : Tendsto (fun R : ℝ => (m / k) * ((R + c) / R) ^ 2) atTop (𝓝 (m / k)) := by
    have h1 : Tendsto (fun R : ℝ => 1 + c * R⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_inv_atTop_zero.const_mul c).const_add (1 : ℝ)
    have h2 : Tendsto (fun R : ℝ => (m / k) * (1 + c * R⁻¹) ^ 2) atTop (𝓝 ((m / k) * 1 ^ 2)) :=
      tendsto_const_nhds.mul (h1.pow 2)
    simp only [one_pow, mul_one] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [add_div, div_self hR.ne', div_eq_mul_inv c R]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  refine Filter.limsup_le_of_le (isCoboundedUnder_le_of_le atTop (ballDensity_nonneg A)) ?_
  have hlt : m / k < m / k + ε := by linarith
  filter_upwards [eventually_gt_atTop (0 : ℝ), ht.eventually (gt_mem_nhds hlt)] with R hR hR'
  exact (ballDensity_le_of_mul_le hk hc h hR).trans hR'.le

namespace Spindle

/-- `12 ×` the `x`-coordinates of the spindle. -/
noncomputable def X : Fin 7 → ℝ :=
  ![0, 6 * √3, 6 * √3, 12 * √3, 5 * √3 - √11, 5 * √3 + √11, 10 * √3]

/-- `12 ×` the `y`-coordinates of the spindle. -/
noncomputable def Y : Fin 7 → ℝ :=
  ![0, 6, -6, 0, √3 * √11 + 5, √3 * √11 - 5, 2 * (√3 * √11)]

/-- The seven points of the Moser spindle. -/
noncomputable def p (i : Fin 7) : P := !₂[X i / 12, Y i / 12]

/-- The eleven unit-distance pairs of the spindle (listed once each). -/
def E (i j : Fin 7) : Bool :=
  (i.val, j.val) ∈ ([(0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (0, 4), (0, 5), (4, 5), (4, 6),
    (5, 6), (3, 6)] : List (ℕ × ℕ))

/-- The spindle graph has independence number `2`. -/
lemma card_le_two_of_indep :
    ∀ T : Finset (Fin 7), (∀ i ∈ T, ∀ j ∈ T, E i j = false) → T.card ≤ 2 := by
  decide +kernel

lemma sub_apply_zero (i j : Fin 7) : (p i - p j) 0 = X i / 12 - X j / 12 := by simp [p]

lemma sub_apply_one (i j : Fin 7) : (p i - p j) 1 = Y i / 12 - Y j / 12 := by simp [p]

/-- The listed pairs are at distance exactly `1`. -/
lemma norm_sub_eq_one {i j : Fin 7} (h : E i j = true) : ‖p i - p j‖ = 1 := by
  have ha : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hb : √11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  have hab : √3 ^ 2 * √11 ^ 2 = 33 := by rw [ha, hb]; norm_num
  apply norm_eq_one_of_sq
  rw [sub_apply_zero, sub_apply_one]
  fin_cases i <;> fin_cases j <;> first
    | exact absurd h (by decide)
    | (simp [X, Y]; first | nlinarith [ha, hb, hab] | (left; norm_num))

lemma norm_p_le (i : Fin 7) : ‖p i‖ ≤ 2 := by
  have ha : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hb : √11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  have hab : √3 ^ 2 * √11 ^ 2 = 33 := by rw [ha, hb]; norm_num
  have h2 : ‖p i‖ ^ 2 ≤ 4 := by
    rw [norm_sq_eq]
    have e0 : p i 0 = X i / 12 := by simp [p]
    have e1 : p i 1 = Y i / 12 := by simp [p]
    rw [e0, e1]
    fin_cases i <;> simp [X, Y] <;> nlinarith [ha, hb, hab]
  nlinarith [norm_nonneg (p i)]

end Spindle

open Spindle in
/-- Seven translates of `A ∩ B_R` along the Moser spindle cover each point at most twice and lie
in `B_{R+2}`. -/
lemma seven_mul_volume_le {A : Set P} (hA : NullMeasurableSet A volume)
    (hfree : Erdos214.UnitDistanceAvoiding A) (R : ℝ) :
    7 * volume (A ∩ ball 0 R) ≤ 2 * volume (ball (0 : P) (R + 2)) := by
  set S := A ∩ ball (0 : P) R
  have hSm : NullMeasurableSet S volume := hA.inter measurableSet_ball.nullMeasurableSet
  have hSA : S ⊆ A := Set.inter_subset_left
  have hSB : S ⊆ ball 0 R := Set.inter_subset_right
  have key : ∀ x : P, (∑ i : Fin 7, (shift S (p i)).indicator (1 : P → ℝ≥0∞) x) ≤
      2 * (ball (0 : P) (R + 2)).indicator (1 : P → ℝ≥0∞) x := by
    intro x
    classical
    simp only [Set.indicator_apply, Pi.one_apply]
    rw [Finset.sum_boole]
    by_cases hx : x ∈ ball (0 : P) (R + 2)
    · rw [if_pos hx, mul_one]
      have hT : (Finset.univ.filter fun i : Fin 7 => x ∈ shift S (p i)).card ≤ 2 := by
        apply card_le_two_of_indep
        intro i hi j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
        cases hE : E i j
        · rfl
        · exact absurd (by rw [dist_eq_norm, add_sub_add_left_eq_sub, norm_sub_eq_one hE])
            (hfree _ (hSA hi) _ (hSA hj))
      exact_mod_cast hT
    · rw [if_neg hx, mul_zero]
      have hT : (Finset.univ.filter fun i : Fin 7 => x ∈ shift S (p i)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro i _ hi
        exact hx (shift_subset_ball_of_norm_le hSB (norm_p_le i) hi)
      simp [hT]
  calc 7 * volume S = ∑ i : Fin 7, volume (shift S (p i)) := by simp [volume_shift]
    _ = ∑ i : Fin 7, ∫⁻ x, (shift S (p i)).indicator (1 : P → ℝ≥0∞) x := by
        congr 1; ext i; rw [lintegral_indicator_one₀ (nullMeasurableSet_shift hSm (p i))]
    _ = ∫⁻ x, ∑ i : Fin 7, (shift S (p i)).indicator (1 : P → ℝ≥0∞) x :=
        (lintegral_finsetSum' _ fun i _ =>
          aemeasurable_const.indicator₀ (nullMeasurableSet_shift hSm (p i))).symm
    _ ≤ ∫⁻ x, 2 * (ball (0 : P) (R + 2)).indicator (1 : P → ℝ≥0∞) x := lintegral_mono key
    _ = 2 * volume (ball (0 : P) (R + 2)) := by
        rw [lintegral_const_mul _ (measurable_one.indicator measurableSet_ball),
          lintegral_indicator_one measurableSet_ball]

/-- A unit-distance-avoiding measurable planar set has upper density at most `2/7`. -/
theorem upperDensity_le_two_sevenths {A : Set P} (hA : NullMeasurableSet A volume)
    (hfree : Erdos214.UnitDistanceAvoiding A) : Erdos232.upperDensity A ≤ 2 / 7 := by
  refine upperDensity_le_of_mul_le (c := 2) (by norm_num) (by norm_num) fun R _ => ?_
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top measure_ball_lt_top.ne)
    (seven_mul_volume_le hA hfree R)
  simpa [ENNReal.toReal_mul] using h

/-- Partial result toward FC `erdos_232` (`m₁ ≤ 1/4`): `m₁ ≤ 2/7`. -/
theorem m₁_le_two_sevenths : Erdos232.m₁ ≤ 2 / 7 := by
  refine csSup_le ⟨_, ∅, nullMeasurableSet_empty, fun x hx => hx.elim, rfl⟩ ?_
  rintro d ⟨A, hA, hfree, rfl⟩
  exact upperDensity_le_two_sevenths hA hfree

end ErdosSwarm.Erdos232

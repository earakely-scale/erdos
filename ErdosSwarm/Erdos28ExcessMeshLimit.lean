import ErdosSwarm.Erdos28ExcessMesh
import ErdosSwarm.Erdos28MeshLimit
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The limiting shifted mesh for Erdős problem 28

The coefficient in `Erdos28ExcessMesh` has a jump of size `√c` at zero,
contributing `√(c(c+2))` to its limit. For `c > 0`, the continuous part
is an upper sum for the integral of `√(2(1-t)+c)/√(2t+c)` on `[0,1]`.
Reflection about `1/2` gives the integral `(1+c) arcsin(1/(1+c))`.
At zero shift, the quarter-circle limit in `Erdos28MeshLimit` gives `π/2`.

Whenever the limiting coefficient is below two, the finite mesh criterion
bounds the weighted representation excess from below. In particular,
every cofinite additive basis has excess at least `5X/16` for all
sufficiently large cutoffs `X`.
-/

open Real Filter Topology Finset MeasureTheory
open scoped Pointwise

namespace ErdosSwarm.Erdos28

/-- The limiting coefficient for a shift of size `c` in the squared prefix envelope. -/
noncomputable def excessMeshLimit (c : ℝ) : ℝ :=
  √(c * (c + 2)) + (1 + c) * arcsin (1 / (1 + c))

private noncomputable def ordinate (c t : ℝ) : ℝ := √(2 * t + c)

private theorem ordinate_mono (c : ℝ) : Monotone (ordinate c) :=
  fun _ _ h => sqrt_le_sqrt (by linarith)

private theorem ordinate_pos {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) : 0 < ordinate c t :=
  sqrt_pos.mpr (by linarith)

private theorem ordinate_sq {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) :
    ordinate c t ^ 2 = 2 * t + c := sq_sqrt (by linarith)

private theorem continuous_ordinate (c : ℝ) : Continuous (ordinate c) := by
  unfold ordinate
  fun_prop

private noncomputable def density (c t : ℝ) : ℝ := ordinate c (1 - t) / ordinate c t

private theorem continuousOn_density {c : ℝ} (hc : 0 < c) :
    ContinuousOn (density c) (Set.Ici 0) := by
  refine ((continuous_ordinate c).comp (continuous_const.sub continuous_id)).continuousOn.div
    (continuous_ordinate c).continuousOn (fun t ht => (ordinate_pos hc ht).ne')

private theorem integrable_density {c a b : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (density c) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  exact (continuousOn_density hc).mono fun _ hx => ha.trans hx.1

/-- Adding the reflected density cancels the asymmetric numerator. -/
private theorem hasDerivAt_reflected_primitive {c t : ℝ} (hc : 0 < c) (ht : t ∈ Set.Icc 0 1) :
    HasDerivAt (fun x => (1 + c) * arcsin ((2 * x - 1) / (1 + c)))
      (density c t + density c (1 - t)) t := by
  have hC : 0 < 1 + c := by linarith
  have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hu := ordinate_pos hc ht.1
  have hv := ordinate_pos hc ht'
  have hz₁ : -1 < (2 * t - 1) / (1 + c) := (lt_div_iff₀ hC).mpr (by linarith [ht.1])
  have hz₂ : (2 * t - 1) / (1 + c) < 1 := (div_lt_iff₀ hC).mpr (by linarith [ht.2])
  have hs : √(1 - ((2 * t - 1) / (1 + c)) ^ 2) =
      ordinate c t * ordinate c (1 - t) / (1 + c) := by
    rw [show 1 - ((2 * t - 1) / (1 + c)) ^ 2 =
      (2 * t + c) * (2 * (1 - t) + c) / (1 + c) ^ 2 by field_simp; ring]
    rw [sqrt_div (mul_nonneg (by linarith [ht.1] : 0 ≤ 2 * t + c) (by linarith)),
      sqrt_mul (by linarith [ht.1] : 0 ≤ 2 * t + c), sqrt_sq hC.le]
    rfl
  have hz := (((hasDerivAt_id t).const_mul 2).sub_const 1).div_const (1 + c)
  have h := ((hasDerivAt_arcsin hz₁.ne' hz₂.ne).comp t hz).const_mul (1 + c)
  apply h.congr_deriv
  unfold density
  simp only [mul_one]
  rw [sub_sub_cancel, hs]
  field_simp [hC.ne', hu.ne', hv.ne']
  nlinarith only [ordinate_sq hc.le ht.1, ordinate_sq hc.le ht']

private theorem integral_density {c : ℝ} (hc : 0 < c) :
    (∫ t in (0 : ℝ)..1, density c t) = (1 + c) * arcsin (1 / (1 + c)) := by
  have hint := integrable_density hc (a := 0) (b := 1) le_rfl zero_le_one
  have href : IntervalIntegrable (fun t => density c (1 - t)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact (continuousOn_density hc).comp (continuous_const.sub continuous_id).continuousOn
      fun _ hx => sub_nonneg.mpr hx.2
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => (1 + c) * arcsin ((2 * x - 1) / (1 + c)))
    (fun x hx => hasDerivAt_reflected_primitive hc (by simpa using hx)) (hint.add href)
  rw [intervalIntegral.integral_add hint href, intervalIntegral.integral_comp_sub_left] at h
  simp only [sub_self, sub_zero, mul_one, mul_zero, zero_sub, neg_div, arcsin_neg] at h
  norm_num at h
  rw [one_div]
  linarith

/-- For each cell the endpoint heights bound the integral against `d√(2t+c)`. -/
private theorem cell_integral_bounds {c a b : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (hab : a ≤ b) :
    (ordinate c b - ordinate c a) * ordinate c (1 - b) ≤ (∫ t in a..b, density c t) ∧
    (∫ t in a..b, density c t) ≤ (ordinate c b - ordinate c a) * ordinate c (1 - a) := by
  have hpos (x : ℝ) (hx : x ∈ Set.uIcc a b) : 0 < ordinate c x :=
    ordinate_pos hc (ha.trans ((Set.uIcc_of_le hab ▸ hx).1))
  have hi : IntervalIntegrable (fun t => (ordinate c t)⁻¹) volume a b :=
    ((continuous_ordinate c).continuousOn.inv₀ (fun x hx => (hpos x hx).ne')).intervalIntegrable
  have hdiff : (∫ t in a..b, (ordinate c t)⁻¹) = ordinate c b - ordinate c a := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hi
    intro t ht
    have ht₀ : 0 ≤ t := ha.trans ((Set.uIcc_of_le hab ▸ ht).1)
    have h := (((hasDerivAt_id t).const_mul 2).add_const c).sqrt
      (show 2 * id t + c ≠ 0 by dsimp; linarith)
    apply h.congr_deriv
    unfold ordinate
    simp only [id_eq, mul_one]
    ring
  have hd := integrable_density hc ha hab
  constructor
  · have h := intervalIntegral.integral_mono_on hab (hi.mul_const (ordinate c (1 - b))) hd
      (fun t ht => show (ordinate c t)⁻¹ * ordinate c (1 - b) ≤ density c t by
        rw [density, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (ordinate_mono c (sub_le_sub_left ht.2 _))
          (inv_nonneg.mpr (sqrt_nonneg _)))
    rwa [intervalIntegral.integral_mul_const, hdiff] at h
  · have h := intervalIntegral.integral_mono_on hab hd (hi.mul_const (ordinate c (1 - a)))
      (fun t ht => show density c t ≤ (ordinate c t)⁻¹ * ordinate c (1 - a) by
        rw [density, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (ordinate_mono c (sub_le_sub_left ht.1 _))
          (inv_nonneg.mpr (sqrt_nonneg _)))
    rwa [intervalIntegral.integral_mul_const, hdiff] at h

private theorem ordinate_increment_le {c a b : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (hab : a ≤ b) :
    ordinate c b - ordinate c a ≤ (b - a) / ordinate c 0 := by
  apply (le_div_iff₀ (ordinate_pos hc le_rfl)).mpr
  have h := add_le_add (ordinate_mono c (ha.trans hab)) (ordinate_mono c ha)
  have hprod := mul_nonneg (sub_nonneg.mpr (ordinate_mono c hab)) (sub_nonneg.mpr h)
  nlinarith only [hprod, ordinate_sq hc.le ha, ordinate_sq hc.le (ha.trans hab)]

private noncomputable def meshTime (q j : ℕ) : ℝ := (j : ℝ) / q

/-- The continuous part uses the true value `√c` at the left endpoint. -/
private noncomputable def regularMesh (q : ℕ) (c : ℝ) : ℝ :=
  ∑ j ∈ range q, (ordinate c (meshTime q (j + 1)) - ordinate c (meshTime q j)) *
    ordinate c (1 - meshTime q j)

private theorem regularMesh_bounds {q : ℕ} (hq : 0 < q) {c : ℝ} (hc : 0 < c) :
    (∫ t in (0 : ℝ)..1, density c t) ≤ regularMesh q c ∧
    regularMesh q c ≤ (∫ t in (0 : ℝ)..1, density c t) +
      ((ordinate c 1 - ordinate c 0) / ordinate c 0) / q := by
  have hqr : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  let t := meshTime q
  have t₀ : t 0 = 0 := by simp [t, meshTime]
  have tq : t q = 1 := by simp [t, meshTime, hqr.ne']
  have ht (j : ℕ) : 0 ≤ t j := by dsimp [t, meshTime]; positivity
  have hstep (j : ℕ) : t (j + 1) - t j = 1 / q := by
    dsimp [t, meshTime]
    push_cast
    ring
  have hle (j : ℕ) : t j ≤ t (j + 1) := by
    have := hstep j
    linarith [one_div_pos.mpr hqr]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := t) (n := q)
    (fun j _ => integrable_density hc (ht j) (hle j))
  rw [t₀, tq] at hsum
  have hcell (j : ℕ) := cell_integral_bounds hc (ht j) (hle j)
  constructor
  · rw [← hsum]
    exact sum_le_sum fun j _ => (hcell j).2
  · let e := (1 / (q : ℝ)) / ordinate c 0
    have htel := sum_range_sub' (fun j => ordinate c (1 - t j)) q
    simp only [t₀, tq, sub_zero, sub_self] at htel
    calc
      regularMesh q c ≤ ∑ j ∈ range q, ((∫ x in t j..t (j + 1), density c x) +
          e * (ordinate c (1 - t j) - ordinate c (1 - t (j + 1)))) := by
        apply sum_le_sum
        intro j _
        have hwidth : ordinate c (t (j + 1)) - ordinate c (t j) ≤ e := by
          simpa only [hstep] using ordinate_increment_le hc (ht j) (hle j)
        have hdrop := ordinate_mono c (sub_le_sub_left (hle j) 1)
        have herr := mul_le_mul_of_nonneg_right hwidth (sub_nonneg.mpr hdrop)
        change (ordinate c (t (j + 1)) - ordinate c (t j)) * ordinate c (1 - t j) ≤ _
        linarith only [(hcell j).1, herr]
      _ = _ := by
        rw [sum_add_distrib, ← mul_sum, hsum, htel]
        dsimp [e]
        ring

private theorem tendsto_regularMesh {c : ℝ} (hc : 0 < c) :
    Tendsto (fun q => regularMesh q c) atTop (𝓝 ((1 + c) * arcsin (1 / (1 + c)))) := by
  rw [← integral_density hc]
  have herr := tendsto_const_div_atTop_nhds_zero_nat ((ordinate c 1 - ordinate c 0) / ordinate c 0)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using
      (tendsto_const_nhds (x := ∫ t in (0 : ℝ)..1, density c t)).add herr)
  · filter_upwards [eventually_gt_atTop 0] with q hq
    exact (regularMesh_bounds hq hc).1
  · filter_upwards [eventually_gt_atTop 0] with q hq
    exact (regularMesh_bounds hq hc).2

private theorem meshTime_reflect {q j : ℕ} (hq : 0 < q) (hj : j ≤ q) :
    meshTime q (q - j) = 1 - meshTime q j := by
  have hqr : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  simp only [meshTime, Nat.cast_sub hj, sub_div, div_self hqr]

/-- The missing initial ordinate contributes its width times the full height. -/
private theorem excessMeshCoeff_eq_jump_add {q : ℕ} (hq : 0 < q) {c : ℝ} (hc : 0 ≤ c) :
    excessMeshCoeff q c = √(c * (c + 2)) + regularMesh q c := by
  have hp (j : ℕ) (hj : 0 < j) : excessMeshProfile q c j = ordinate c (meshTime q j) := by
    simp [excessMeshProfile, hj.ne', ordinate, meshTime, mul_div_assoc]
  have hterm (j : ℕ) (hj : j ∈ range q) :
      (excessMeshProfile q c (j + 1) - excessMeshProfile q c j) * excessMeshProfile q c (q - j) =
        (if j = 0 then √(c * (c + 2)) else 0) +
          (ordinate c (meshTime q (j + 1)) - ordinate c (meshTime q j)) *
            ordinate c (1 - meshTime q j) := by
    have hjq := mem_range.mp hj
    rw [hp (j + 1) (Nat.succ_pos j), hp (q - j) (Nat.sub_pos_of_lt hjq),
      meshTime_reflect hq hjq.le]
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simp [meshTime, ordinate, sqrt_mul hc, add_comm c 2]
      ring
    · rw [hp j hjpos, if_neg hjpos.ne', zero_add]
  unfold excessMeshCoeff prefixMeshSum
  rw [sum_congr rfl hterm, sum_add_distrib]
  simp only [sum_ite_eq', mem_range, if_pos hq, regularMesh]

@[simp] theorem excessMeshLimit_zero : excessMeshLimit 0 = π / 2 := by
  simp [excessMeshLimit]

/-- At the shift `5/16`, the cubic lower bound on sine gives `arcsin (16/21) ≤ 7/8`. -/
theorem excessMeshLimit_five_sixteenths_lt_two : excessMeshLimit (5 / 16) < 2 := by
  have hs : arcsin (16 / 21) ≤ 7 / 8 := by
    apply (arcsin_le_iff_le_sin (by constructor <;> norm_num)
      (by constructor <;> linarith [pi_gt_three])).mpr
    linarith only [sin_gt_sub_cube (by norm_num : (0 : ℝ) < 7 / 8),
      show (16 / 21 : ℝ) ≤ 7 / 8 - (7 / 8) ^ 3 / 6 by norm_num]
  have hr : √((5 / 16 : ℝ) * (5 / 16 + 2)) < 109 / 128 :=
    (sqrt_lt' (by norm_num)).mpr (by norm_num)
  unfold excessMeshLimit
  norm_num at hs hr ⊢
  linarith

/-- The shifted staircase coefficients converge for every nonnegative shift. -/
theorem tendsto_excessMeshCoeff {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun q : ℕ => excessMeshCoeff q c) atTop (𝓝 (excessMeshLimit c)) := by
  rcases hc.eq_or_lt with rfl | hc
  · rw [excessMeshLimit_zero]
    have h := tendsto_meshCoeff_div.const_mul 2
    rw [show 2 * (π / 4) = π / 2 by ring] at h
    apply h.congr' (Eventually.of_forall fun q => ?_)
    rw [excessMeshCoeff_zero_shift]
    ring
  · apply ((tendsto_regularMesh hc).const_add √(c * (c + 2))).congr'
    filter_upwards [eventually_gt_atTop 0] with q hq
    exact (excessMeshCoeff_eq_jump_add hq hc.le).symm

/-- Every shift whose limiting coefficient is below two gives an eventual
lower bound on the normalized excess of a cofinite additive basis. -/
theorem eventually_le_excessMass_div_of_meshLimit (A : Set ℕ) (hA : (A + A)ᶜ.Finite)
    {c : ℝ} (hc : 0 ≤ c) (hlim : excessMeshLimit c < 2) :
    ∀ᶠ X : ℕ in atTop, c ≤ (representationExcessMass A X : ℝ) / X := by
  obtain ⟨q, hq, hcoeff⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_excessMeshCoeff hc).eventually_lt_const hlim)).exists
  exact eventually_le_excessMass_div_of_mesh A hA hq hc hcoeff

/-- Every cofinite additive basis has weighted representation excess at least
`5X/16` at every sufficiently large cutoff `X`. -/
theorem eventually_five_sixteenths_le_excessMass_div (A : Set ℕ) (hA : (A + A)ᶜ.Finite) :
    ∀ᶠ X : ℕ in atTop, 5 / 16 ≤ (representationExcessMass A X : ℝ) / X :=
  eventually_le_excessMass_div_of_meshLimit A hA (by norm_num) excessMeshLimit_five_sixteenths_lt_two

end ErdosSwarm.Erdos28

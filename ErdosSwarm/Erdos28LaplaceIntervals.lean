import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# From half-power Laplace limits to interval counts

After weighting by `exp (-x)`, the change of variables `y = exp (-x)`
turns the positive integral Laplace rates into polynomial moments on `[0,1]`.
Their reference integral is Gaussian in the variable `z = √x`. Polynomial
approximation therefore gives convergence on continuous tests. Removing the
exponential weight on a bounded interval leaves constant density in `z`.
-/

namespace ErdosSwarm.Erdos28

open Filter Finset MeasureTheory Real Topology
open scoped Classical

noncomputable section

private def sample {α : Type*} (s : Finset α) (w x : α → ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ a ∈ s, w a * exp (-x a) * f (exp (-x a))

private def gaussianMean (C : ℝ) (f : ℝ → ℝ) : ℝ :=
  (2 * C / √π) * ∫ z in Set.Ioi (0 : ℝ), exp (-(z ^ 2)) * f (exp (-(z ^ 2)))

private lemma exp_mem_unit {x : ℝ} (hx : 0 ≤ x) : exp (-x) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(exp_pos _).le, exp_le_one_iff.mpr (neg_nonpos.mpr hx)⟩

private lemma gaussian_integrable {f : ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn (fun z : ℝ => exp (-(z ^ 2)) * f (exp (-(z ^ 2)))) (Set.Ioi 0) := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  have hg : Integrable (fun z : ℝ => exp (-(z ^ 2))) := by
    simpa using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
  have hc : Continuous (fun z : ℝ => f (exp (-(z ^ 2)))) := by fun_prop
  exact (hg.bdd_mul hc.aestronglyMeasurable
    (.of_forall fun z => hB _ (exp_mem_unit (sq_nonneg z)))).integrableOn.congr_fun
      (fun _ _ => mul_comm ..) measurableSet_Ioi

private lemma gaussianMean_add (C : ℝ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    gaussianMean C (fun y => f y + g y) = gaussianMean C f + gaussianMean C g := by
  simp only [gaussianMean, mul_add, integral_add (gaussian_integrable hf) (gaussian_integrable hg)]

private lemma gaussianMean_mono {C : ℝ} (hC : 0 ≤ C) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hfg : ∀ y ∈ Set.Icc (0 : ℝ) 1, f y ≤ g y) :
    gaussianMean C f ≤ gaussianMean C g := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact integral_mono (gaussian_integrable hf) (gaussian_integrable hg)
    (fun z => mul_le_mul_of_nonneg_left (hfg _ (exp_mem_unit (sq_nonneg z))) (exp_pos _).le)

private lemma gaussian_power (n : ℕ) (x : ℝ) :
    exp (-x) * exp (-x) ^ n = exp (-((n + 1 : ℕ) : ℝ) * x) := by
  rw [← exp_nat_mul, ← exp_add]
  congr 1
  push_cast
  ring

private lemma gaussianMean_monomial (C : ℝ) (n : ℕ) (a : ℝ) :
    gaussianMean C (fun y => (Polynomial.monomial n a).eval y) = a * (C / √(n + 1 : ℕ)) := by
  have point (z : ℝ) : exp (-(z ^ 2)) * (Polynomial.monomial n a).eval (exp (-(z ^ 2))) =
      a * exp (-((n + 1 : ℕ) : ℝ) * z ^ 2) := by
    rw [Polynomial.eval_monomial, mul_left_comm, gaussian_power]
  simp only [gaussianMean, point, integral_const_mul, integral_gaussian_Ioi, sqrt_div pi_pos.le]
  have hπ := (sqrt_pos.2 pi_pos).ne'
  have hn : √((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

private lemma gaussianMean_const (C d : ℝ) : gaussianMean C (fun _ => d) = d * C := by
  simpa using gaussianMean_monomial C 0 d

variable {ι : ℕ → Type*} (S : (j : ℕ) → Finset (ι j)) (w x : (j : ℕ) → ι j → ℝ)
  {C : ℝ}

private lemma sample_polynomial
    (hLap : ∀ k : ℕ, 0 < k → Tendsto
      (fun j => ∑ a ∈ S j, w j a * exp (-(k : ℝ) * x j a)) atTop (𝓝 (C / √k)))
    (p : Polynomial ℝ) :
    Tendsto (fun j => sample (S j) (w j) (x j) (fun y => p.eval y)) atTop
      (𝓝 (gaussianMean C (fun y => p.eval y))) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [Polynomial.eval_add, sample, mul_add, sum_add_distrib,
      gaussianMean_add C p.continuous q.continuous] using hp.add hq
  | monomial n d =>
    have point (j : ℕ) (a : ι j) :
        w j a * exp (-x j a) * (Polynomial.monomial n d).eval (exp (-x j a)) =
          d * (w j a * exp (-((n + 1 : ℕ) : ℝ) * x j a)) := by
      rw [Polynomial.eval_monomial, ← gaussian_power]
      ring
    simpa only [sample, point, ← mul_sum, gaussianMean_monomial] using
      (hLap (n + 1) (Nat.succ_pos _)).const_mul d

private lemma sample_error {α : Type*} (s : Finset α) (w x : α → ℝ)
    (hw : ∀ a ∈ s, 0 ≤ w a) (hx : ∀ a ∈ s, 0 ≤ x a) {f g : ℝ → ℝ} {δ : ℝ}
    (hfg : ∀ y ∈ Set.Icc (0 : ℝ) 1, |f y - g y| ≤ δ) :
    |sample s w x f - sample s w x g| ≤ (∑ a ∈ s, w a * exp (-x a)) * δ := by
  simp only [sample, ← sum_sub_distrib, sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun a ha => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg (hw a ha) (exp_pos _).le)]
  exact mul_le_mul_of_nonneg_left (hfg _ (exp_mem_unit (hx a ha)))
    (mul_nonneg (hw a ha) (exp_pos _).le)

private lemma sample_continuous (hw : ∀ j a, a ∈ S j → 0 ≤ w j a)
    (hx : ∀ j a, a ∈ S j → 0 ≤ x j a) (hC : 0 ≤ C)
    (hLap : ∀ k : ℕ, 0 < k → Tendsto
      (fun j => ∑ a ∈ S j, w j a * exp (-(k : ℝ) * x j a)) atTop (𝓝 (C / √k)))
    {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun j => sample (S j) (w j) (x j) f) atTop (𝓝 (gaussianMean C f)) := by
  have hmass : Tendsto (fun j => ∑ a ∈ S j, w j a * exp (-x j a)) atTop (𝓝 C) := by
    simpa using hLap 1 (by decide)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / (4 * (C + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hscale : δ * (4 * (C + 1)) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf.continuousOn δ hδ
  have hfg := gaussianMean_mono hC hf (p.continuous.add (continuous_const (y := δ)))
    (fun y hy => by have := (abs_lt.mp (hp y hy)).1; dsimp; linarith)
  have hgf := gaussianMean_mono hC p.continuous (hf.add (continuous_const (y := δ)))
    (fun y hy => by have := (abs_lt.mp (hp y hy)).2; dsimp; linarith)
  change gaussianMean C f ≤ gaussianMean C (fun y => p.eval y + δ) at hfg
  change gaussianMean C (fun y => p.eval y) ≤ gaussianMean C (fun y => f y + δ) at hgf
  rw [gaussianMean_add C p.continuous continuous_const, gaussianMean_const] at hfg
  rw [gaussianMean_add C hf continuous_const, gaussianMean_const] at hgf
  have hmodel : |gaussianMean C (fun y => p.eval y) - gaussianMean C f| ≤ δ * C :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hpoly := sample_polynomial S w x hLap p
  filter_upwards [hmass.eventually_lt_const (lt_add_one C),
    Metric.tendsto_nhds.mp hpoly (ε / 2) (by positivity)] with j hj he
  rw [Real.dist_eq] at he ⊢
  have hs := sample_error (S j) (w j) (x j) (hw j) (hx j)
    (f := f) (g := fun y => p.eval y) (fun y hy => by rw [abs_sub_comm]; exact (hp y hy).le)
  have h₁ := abs_sub_le (sample (S j) (w j) (x j) f)
    (sample (S j) (w j) (x j) (fun y => p.eval y)) (gaussianMean C f)
  have h₂ := abs_sub_le (sample (S j) (w j) (x j) (fun y => p.eval y))
    (gaussianMean C (fun y => p.eval y)) (gaussianMean C f)
  nlinarith only [h₁, h₂, hs, he, hmodel, hscale, hδ, mul_lt_mul_of_pos_right hj hδ]

/-- Undo the exponential weighting for a continuous test in the square-root
coordinate. Clamping its argument away from zero gives a continuous test on
the whole moment interval, even at the endpoint corresponding to infinity. -/
private lemma tendsto_sqrt_test (hw : ∀ j a, a ∈ S j → 0 ≤ w j a)
    (hx : ∀ j a, a ∈ S j → 0 ≤ x j a) (hC : 0 ≤ C)
    (hLap : ∀ k : ℕ, 0 < k → Tendsto
      (fun j => ∑ a ∈ S j, w j a * exp (-(k : ℝ) * x j a)) atTop (𝓝 (C / √k)))
    {h : ℝ → ℝ} (hh : Continuous h) {R : ℝ} (hR : 0 ≤ R) (hzero : ∀ z, R ≤ z → h z = 0) :
    Tendsto (fun j => ∑ a ∈ S j, w j a * h (√(x j a))) atTop
      (𝓝 ((2 * C / √π) * ∫ z in Set.Ioi (0 : ℝ), h z)) := by
  let m (y : ℝ) := max (exp (-(R ^ 2))) y
  let g (y : ℝ) := h (√(-log (m y))) / m y
  have hm : Continuous m := continuous_const.max continuous_id
  have hpos (y : ℝ) : 0 < m y := (exp_pos _).trans_le (le_max_left ..)
  have hg : Continuous g :=
    (hh.comp (continuous_sqrt.comp (hm.log fun y => (hpos y).ne').neg)).div hm
      (fun y => (hpos y).ne')
  have cancel (t : ℝ) : exp (-t) * g (exp (-t)) = h (√t) := by
    by_cases hb : t ≤ R ^ 2
    · have he : m (exp (-t)) = exp (-t) := max_eq_right (exp_le_exp.mpr (by linarith))
      simp only [g, he, log_exp, neg_neg]
      field_simp
    · have he : m (exp (-t)) = exp (-(R ^ 2)) := max_eq_left (exp_le_exp.mpr (by linarith))
      have hr : R ≤ √t := (sqrt_sq hR).symm.le.trans (sqrt_le_sqrt (le_of_not_ge hb))
      simp [g, he, sqrt_sq hR, hzero R le_rfl, hzero _ hr]
  have hs (j : ℕ) : sample (S j) (w j) (x j) g = ∑ a ∈ S j, w j a * h (√(x j a)) := by
    unfold sample
    exact sum_congr rfl fun a _ => by rw [mul_assoc, cancel]
  have hlim : gaussianMean C g = (2 * C / √π) * ∫ z in Set.Ioi (0 : ℝ), h z := by
    apply congrArg ((2 * C / √π) * ·)
    apply setIntegral_congr_fun measurableSet_Ioi
    intro z hz
    exact (cancel (z ^ 2)).trans (congrArg h (sqrt_sq (le_of_lt hz)))
  simpa only [hs, hlim] using sample_continuous S w x hw hx hC hLap hg

private def cutoff (r : ℝ) : ℝ → ℝ := (Set.Iio r).indicator (fun _ => 1)

private lemma cutoff_integrable (r : ℝ) : IntegrableOn (cutoff r) (Set.Ioi (0 : ℝ)) := by
  rw [cutoff, integrableOn_indicator_iff measurableSet_Iio, Set.inter_comm, Set.Ioi_inter_Iio]
  exact integrableOn_const measure_Ioo_lt_top.ne

private lemma cutoff_integral {r : ℝ} (hr : 0 ≤ r) :
    ∫ z in Set.Ioi (0 : ℝ), cutoff r z = r := by
  simp [cutoff, setIntegral_indicator measurableSet_Iio, Set.Ioi_inter_Iio,
    volume_real_Ioo, max_eq_left hr]

/-- Linear between its two endpoints, one to their left and zero to their right. -/
private def ramp (a b z : ℝ) : ℝ := min 1 (max 0 ((b - z) / (b - a)))

private lemma ramp_continuous (a b : ℝ) : Continuous (ramp a b) := by
  unfold ramp
  fun_prop

private lemma ramp_zero {a b : ℝ} (hab : a < b) (z : ℝ) (hz : b ≤ z) : ramp a b z = 0 := by
  have h : (b - z) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hz) (sub_nonneg.mpr hab.le)
  simp [ramp, max_eq_left h]

private lemma ramp_bounds {a b : ℝ} (hab : a < b) (z : ℝ) :
    cutoff a z ≤ ramp a b z ∧ ramp a b z ≤ cutoff b z := by
  simp only [cutoff, Set.indicator_apply, Set.mem_Iio]
  constructor
  · split_ifs with h
    · have hdiv : 1 ≤ (b - z) / (b - a) := (le_div_iff₀ (sub_pos.mpr hab)).mpr (by linarith)
      exact le_min le_rfl (hdiv.trans (le_max_right ..))
    · exact le_min zero_le_one (le_max_left ..)
  · split_ifs with h
    · exact min_le_left ..
    · rw [ramp_zero hab z (le_of_not_gt h)]

private lemma ramp_integral_bounds {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    a ≤ ∫ z in Set.Ioi (0 : ℝ), ramp a b z ∧ ∫ z in Set.Ioi (0 : ℝ), ramp a b z ≤ b := by
  have hi : IntegrableOn (ramp a b) (Set.Ioi (0 : ℝ)) := by
    refine (cutoff_integrable b).mono' (ramp_continuous a b).aestronglyMeasurable
      (.of_forall fun z => ?_)
    have hp : 0 ≤ ramp a b z := le_min zero_le_one (le_max_left ..)
    simpa only [Real.norm_eq_abs, abs_of_nonneg hp] using (ramp_bounds hab z).2
  exact ⟨(cutoff_integral ha).symm.le.trans
    (integral_mono (cutoff_integrable a) hi (fun z => (ramp_bounds hab z).1)),
    (integral_mono hi (cutoff_integrable b) (fun z => (ramp_bounds hab z).2)).trans
      (cutoff_integral (ha.trans hab.le)).le⟩

private lemma tendsto_sqrt_prefix (hw : ∀ j a, a ∈ S j → 0 ≤ w j a)
    (hx : ∀ j a, a ∈ S j → 0 ≤ x j a) (hC : 0 ≤ C)
    (hLap : ∀ k : ℕ, 0 < k → Tendsto
      (fun j => ∑ a ∈ S j, w j a * exp (-(k : ℝ) * x j a)) atTop (𝓝 (C / √k)))
    {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun j => ∑ a ∈ S j, w j a * cutoff r (√(x j a))) atTop
      (𝓝 ((2 * C / √π) * r)) := by
  let D := 2 * C / √π
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let test (f : ℝ → ℝ) (j : ℕ) := ∑ a ∈ S j, w j a * f (√(x j a))
  change Tendsto (test (cutoff r)) atTop (𝓝 (D * r))
  rcases hr.eq_or_lt with rfl | hr
  · have hz (j : ℕ) : test (cutoff 0) j = 0 := by
      simp [test, cutoff, not_lt.mpr (sqrt_nonneg _)]
    rw [show test (cutoff 0) = fun _ => 0 from funext hz, mul_zero]
    exact tendsto_const_nhds
  have hmono {f g : ℝ → ℝ} (hle : ∀ z, f z ≤ g z) (j : ℕ) : test f j ≤ test g j :=
    sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hle _) (hw j a ha)
  have htest {a b : ℝ} (hb : 0 ≤ b) (hab : a < b) :
      Tendsto (test (ramp a b)) atTop (𝓝 (D * ∫ z in Set.Ioi (0 : ℝ), ramp a b z)) :=
    tendsto_sqrt_test S w x hw hx hC hLap (ramp_continuous a b) hb (ramp_zero hab)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let d := min (r / 2) (ε / (2 * (D + 1)))
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  have hdr : d ≤ r / 2 := min_le_left ..
  have hscale : d * (2 * (D + 1)) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  have hdD : D * d < ε := by nlinarith only [hscale, hd, hε]
  have hleft : 0 ≤ r - d := by linarith
  have hab : r - d < r := by linarith
  have hbc : r < r + d := by linarith
  have hlo := mul_le_mul_of_nonneg_left (ramp_integral_bounds hleft hab).1 hD
  have hhi := mul_le_mul_of_nonneg_left (ramp_integral_bounds hr.le hbc).2 hD
  have hlo' : D * r - ε < D * ∫ z in Set.Ioi (0 : ℝ), ramp (r - d) r z := by
    nlinarith only [hlo, hdD]
  have hhi' : D * (∫ z in Set.Ioi (0 : ℝ), ramp r (r + d) z) < D * r + ε := by
    nlinarith only [hhi, hdD]
  filter_upwards [(htest hr.le hab).eventually_const_lt hlo',
    (htest (hr.le.trans hbc.le) hbc).eventually_lt_const hhi'] with j hjlo hjhi
  have hl := hjlo.trans_le (hmono (fun z => (ramp_bounds hab z).2) j)
  have hu := (hmono (fun z => (ramp_bounds hbc z).1) j).trans_lt hjhi
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- For finite positive sums at nonnegative positions, Laplace limits
`C / √k` at the positive integers determine the total weight in every bounded
half-open interval. The ambient index type may vary with the cutoff. -/
theorem tendsto_Ico_sum_of_laplace_sqrt (hw : ∀ j a, a ∈ S j → 0 ≤ w j a)
    (hx : ∀ j a, a ∈ S j → 0 ≤ x j a) (hC : 0 ≤ C)
    (hLap : ∀ k : ℕ, 0 < k → Tendsto
      (fun j => ∑ a ∈ S j, w j a * exp (-(k : ℝ) * x j a)) atTop (𝓝 (C / √k)))
    {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) :
    Tendsto (fun j => ∑ a ∈ (S j).filter (fun a => u ≤ x j a ∧ x j a < v), w j a) atTop
      (𝓝 ((2 * C / √π) * (√v - √u))) := by
  have h := (tendsto_sqrt_prefix S w x hw hx hC hLap (sqrt_nonneg v)).sub
    (tendsto_sqrt_prefix S w x hw hx hC hLap (sqrt_nonneg u))
  rw [← mul_sub] at h
  apply h.congr
  intro j
  rw [← sum_sub_distrib, sum_filter]
  apply sum_congr rfl
  intro a ha
  have hcut {t : ℝ} (ht : 0 ≤ t) : √(x j a) < √t ↔ x j a < t := by
    rw [← sq_lt_sq₀ (sqrt_nonneg _) (sqrt_nonneg _), sq_sqrt (hx j a ha), sq_sqrt ht]
  simp only [cutoff, Set.indicator_apply, Set.mem_Iio, hcut hu, hcut (hu.trans huv.le)]
  by_cases hxu : x j a < u
  · simp [hxu, hxu.trans huv, not_le.mpr hxu]
  · by_cases hxv : x j a < v <;> simp [hxu, hxv, le_of_not_gt hxu]

end
end ErdosSwarm.Erdos28

import ErdosSwarm.Erdos28Mesh
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The finite-mesh coefficient for Erdős problem 28 tends to `π/4`

`ErdosSwarm.Erdos28Mesh` shows that a cofinite additive basis `A` satisfies
`c √n < |A ∩ [0,n)|` infinitely often whenever `c² · meshCoeff q < 2q` for some
`q > 0`, where `meshCoeff q = ∑_{j<q} (√(j+1) - √j) √(q-j)`.

Dividing by `q`, the coefficient is the left (upper) Riemann sum of the
decreasing profile `x ↦ √(1 - x²)` over the partition `√(j/q)` of `[0,1]`:
the factor `(√(j+1) - √j)/√q` is the width of the `j`-th cell and
`√(q-j)/√q = √(1 - j/q)` is the height at its left end. Every cell has width at
most `1/√q`, and the profile drops by `1` in total, so

  `π/4 ≤ meshCoeff q / q ≤ π/4 + 1/√q`,

using Mathlib's `∫_{-1}^{1} √(1 - x²) = π/2`. Hence `meshCoeff q / q → π/4`, and
every `0 ≤ c < √(8/π)` has some mesh with `c² · meshCoeff q < 2q`. This gives
`c √n < |A ∩ [0,n)|` infinitely often for each such `c`, an unconditional
necessary counting bound for a cofinite basis. The elementary counting argument
is the one in `ErdosSwarm.Erdos28Mesh`; this file does not resolve Erdős #28.
-/

open Real Filter Topology Finset
open scoped Pointwise

namespace ErdosSwarm.Erdos28

/-- The quarter-circle profile `x ↦ √(1 - x²)`. -/
noncomputable def quarterCircle (x : ℝ) : ℝ := √(1 - x ^ 2)

lemma continuous_quarterCircle : Continuous quarterCircle := by
  unfold quarterCircle; fun_prop

lemma quarterCircle_neg (x : ℝ) : quarterCircle (-x) = quarterCircle x := by
  simp [quarterCircle]

lemma quarterCircle_antitoneOn : AntitoneOn quarterCircle (Set.Ici 0) := by
  intro a ha b _ hab
  unfold quarterCircle
  apply Real.sqrt_le_sqrt
  have : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha hab 2
  linarith

lemma integral_quarterCircle : ∫ x in (0 : ℝ)..1, quarterCircle x = π / 4 := by
  have h := integral_sqrt_one_sub_sq
  have hi : ∀ a b : ℝ, IntervalIntegrable quarterCircle MeasureTheory.volume a b :=
    fun a b => continuous_quarterCircle.intervalIntegrable a b
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hi (-1) 0) (hi 0 1)
  have hneg : ∫ x in (-1 : ℝ)..0, quarterCircle x = ∫ x in (0 : ℝ)..1, quarterCircle x := by
    have := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) quarterCircle
    simp only [quarterCircle_neg, neg_zero] at this
    exact this.symm
  have h' : ∫ x in (-1 : ℝ)..1, quarterCircle x = π / 2 := h
  linarith

/-- The mesh points `√(j/q)`. -/
noncomputable def meshPt (q j : ℕ) : ℝ := √(j : ℝ) / √(q : ℝ)

lemma meshPt_zero (q : ℕ) : meshPt q 0 = 0 := by simp [meshPt]

lemma meshPt_self {q : ℕ} (hq : 0 < q) : meshPt q q = 1 := by
  have : (0 : ℝ) < √(q : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hq)
  simp [meshPt, this.ne']

lemma meshPt_nonneg (q j : ℕ) : 0 ≤ meshPt q j := by
  unfold meshPt; positivity

lemma meshPt_mono (q j : ℕ) : meshPt q j ≤ meshPt q (j + 1) := by
  unfold meshPt
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply Real.sqrt_le_sqrt
  push_cast; linarith

lemma sqrt_succ_sub_sqrt_le_one (j : ℕ) : √((j : ℝ) + 1) - √(j : ℝ) ≤ 1 := by
  have h1 := Real.sq_sqrt (show (0 : ℝ) ≤ (j : ℝ) + 1 by positivity)
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ (j : ℝ) by positivity)
  have h3 := Real.sqrt_nonneg ((j : ℝ) + 1)
  have h4 := Real.sqrt_nonneg (j : ℝ)
  nlinarith

lemma meshPt_gap_le {q : ℕ} (hq : 0 < q) (j : ℕ) :
    meshPt q (j + 1) - meshPt q j ≤ 1 / √(q : ℝ) := by
  have hs : (0 : ℝ) < √(q : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hq)
  unfold meshPt
  rw [← sub_div]
  apply div_le_div_of_nonneg_right _ hs.le
  have := sqrt_succ_sub_sqrt_le_one j
  push_cast
  linarith

lemma quarterCircle_meshPt {q j : ℕ} (hq : 0 < q) (hj : j ≤ q) :
    quarterCircle (meshPt q j) = √((q - j : ℕ) : ℝ) / √(q : ℝ) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  unfold quarterCircle meshPt
  rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hqr.le, Nat.cast_sub hj,
    ← Real.sqrt_div' _ hqr.le]
  congr 1
  field_simp

/-- Rewriting the mesh coefficient as a left Riemann sum for `quarterCircle`. -/
lemma meshCoeff_div_eq_riemannSum {q : ℕ} (hq : 0 < q) :
    meshCoeff q / q =
      ∑ j ∈ Finset.range q, (meshPt q (j + 1) - meshPt q j) * quarterCircle (meshPt q j) := by
  have hs : (0 : ℝ) < √(q : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hq)
  have hsq : √(q : ℝ) * √(q : ℝ) = q := Real.mul_self_sqrt (by positivity)
  rw [meshCoeff, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  have hjq : j ≤ q := (Finset.mem_range.mp hj).le
  rw [quarterCircle_meshPt hq hjq]
  unfold meshPt
  push_cast
  rw [← sub_div, div_mul_div_comm, hsq]

lemma le_riemannSum {q : ℕ} (hq : 0 < q) :
    ∫ x in (0 : ℝ)..1, quarterCircle x ≤
      ∑ j ∈ Finset.range q, (meshPt q (j + 1) - meshPt q j) * quarterCircle (meshPt q j) := by
  have hi : ∀ a b : ℝ, IntervalIntegrable quarterCircle MeasureTheory.volume a b :=
    fun a b => continuous_quarterCircle.intervalIntegrable a b
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (f := quarterCircle)
    (μ := MeasureTheory.volume) (a := meshPt q) (n := q) (fun k _ => hi _ _)
  rw [meshPt_zero, meshPt_self hq] at hsum
  rw [← hsum]
  apply Finset.sum_le_sum
  intro j _
  have hle := meshPt_mono q j
  have := intervalIntegral.integral_mono_on hle (hi _ _)
    (intervalIntegrable_const (c := quarterCircle (meshPt q j)))
    (fun x hx => quarterCircle_antitoneOn (meshPt_nonneg q j)
      ((meshPt_nonneg q j).trans hx.1) hx.1)
  simpa [intervalIntegral.integral_const, smul_eq_mul] using this

lemma riemannSum_le {q : ℕ} (hq : 0 < q) :
    ∑ j ∈ Finset.range q, (meshPt q (j + 1) - meshPt q j) * quarterCircle (meshPt q j) ≤
      (∫ x in (0 : ℝ)..1, quarterCircle x) + 1 / √(q : ℝ) := by
  have hi : ∀ a b : ℝ, IntervalIntegrable quarterCircle MeasureTheory.volume a b :=
    fun a b => continuous_quarterCircle.intervalIntegrable a b
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (f := quarterCircle)
    (μ := MeasureTheory.volume) (a := meshPt q) (n := q) (fun k _ => hi _ _)
  rw [meshPt_zero, meshPt_self hq] at hsum
  have htel := Finset.sum_range_sub' (fun j => quarterCircle (meshPt q j)) q
  simp only [meshPt_zero, meshPt_self hq] at htel
  have h0 : quarterCircle 0 = 1 := by simp [quarterCircle]
  have h1 : quarterCircle 1 = 0 := by simp [quarterCircle]
  rw [h0, h1] at htel
  -- termwise bound
  have hterm : ∀ j ∈ Finset.range q,
      (meshPt q (j + 1) - meshPt q j) * quarterCircle (meshPt q j) ≤
        (∫ x in meshPt q j..meshPt q (j + 1), quarterCircle x) +
          1 / √(q : ℝ) * (quarterCircle (meshPt q j) - quarterCircle (meshPt q (j + 1))) := by
    intro j _
    have hle := meshPt_mono q j
    have hlow := intervalIntegral.integral_mono_on hle
      (intervalIntegrable_const (c := quarterCircle (meshPt q (j + 1)))) (hi _ _)
      (fun x hx => quarterCircle_antitoneOn ((meshPt_nonneg q j).trans hx.1)
        ((meshPt_nonneg q j).trans hle) hx.2)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hlow
    have hdrop : 0 ≤ quarterCircle (meshPt q j) - quarterCircle (meshPt q (j + 1)) := by
      have := quarterCircle_antitoneOn (meshPt_nonneg q j) ((meshPt_nonneg q j).trans hle) hle
      linarith
    have hgap := meshPt_gap_le hq j
    have : (meshPt q (j + 1) - meshPt q j) *
        (quarterCircle (meshPt q j) - quarterCircle (meshPt q (j + 1))) ≤
        1 / √(q : ℝ) * (quarterCircle (meshPt q j) - quarterCircle (meshPt q (j + 1))) :=
      mul_le_mul_of_nonneg_right hgap hdrop
    nlinarith
  calc ∑ j ∈ Finset.range q, (meshPt q (j + 1) - meshPt q j) * quarterCircle (meshPt q j)
      ≤ ∑ j ∈ Finset.range q, ((∫ x in meshPt q j..meshPt q (j + 1), quarterCircle x) +
          1 / √(q : ℝ) * (quarterCircle (meshPt q j) - quarterCircle (meshPt q (j + 1)))) :=
        Finset.sum_le_sum hterm
    _ = (∫ x in (0 : ℝ)..1, quarterCircle x) + 1 / √(q : ℝ) := by
        rw [Finset.sum_add_distrib, hsum, ← Finset.mul_sum, htel, sub_zero, mul_one]

/-- Explicit two-sided bound: `π/4 ≤ meshCoeff q / q ≤ π/4 + 1/√q` for `q > 0`. -/
theorem pi_div_four_le_meshCoeff_div {q : ℕ} (hq : 0 < q) : π / 4 ≤ meshCoeff q / q := by
  rw [meshCoeff_div_eq_riemannSum hq, ← integral_quarterCircle]
  exact le_riemannSum hq

theorem meshCoeff_div_le {q : ℕ} (hq : 0 < q) : meshCoeff q / q ≤ π / 4 + 1 / √(q : ℝ) := by
  rw [meshCoeff_div_eq_riemannSum hq, ← integral_quarterCircle]
  exact riemannSum_le hq

/-- The normalized finite-mesh coefficient converges to `π/4`. -/
theorem tendsto_meshCoeff_div : Tendsto (fun q : ℕ => meshCoeff q / q) atTop (𝓝 (π / 4)) := by
  have hlim : Tendsto (fun q : ℕ => π / 4 + 1 / √(q : ℝ)) atTop (𝓝 (π / 4)) := by
    have : Tendsto (fun q : ℕ => 1 / √(q : ℝ)) atTop (𝓝 0) := by
      simp only [one_div]
      exact tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa using tendsto_const_nhds.add this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with q hq
    exact pi_div_four_le_meshCoeff_div hq
  · filter_upwards [eventually_gt_atTop 0] with q hq
    exact meshCoeff_div_le hq

/-- Any strict upper bound for `c² π/4` also bounds the normalized coefficient
of some positive finite mesh. -/
theorem exists_meshCoeff_lt_mul {c b : ℝ} (hlt : c ^ 2 * (π / 4) < b) :
    ∃ q : ℕ, 0 < q ∧ c ^ 2 * meshCoeff q < b * (q : ℝ) := by
  have hlim : Tendsto (fun q : ℕ => c ^ 2 * (meshCoeff q / q)) atTop (𝓝 (c ^ 2 * (π / 4))) :=
    tendsto_meshCoeff_div.const_mul _
  obtain ⟨q, hq, h⟩ := ((eventually_gt_atTop 0).and (hlim.eventually_lt_const hlt)).exists
  exact ⟨q, hq, (div_lt_iff₀ (Nat.cast_pos.mpr hq)).mp (by simpa only [mul_div_assoc] using h)⟩

/-- If `c² < 8/π`, some finite mesh satisfies the hypothesis of
`frequently_prefixCount_gt_of_mesh`. -/
theorem exists_meshCoeff_lt {c : ℝ} (hc : c ^ 2 < 8 / π) :
    ∃ q : ℕ, 0 < q ∧ c ^ 2 * meshCoeff q < 2 * (q : ℝ) := by
  apply exists_meshCoeff_lt_mul
  linarith only [(lt_div_iff₀ Real.pi_pos).mp hc]

/-- Every cofinite additive basis exceeds `c √n` infinitely often whenever
`0 ≤ c` and `c² < 8/π`. -/
theorem frequently_prefixCount_gt_of_sq_lt (A : Set ℕ) (hA : (A + A)ᶜ.Finite) {c : ℝ}
    (hc : 0 ≤ c) (hc8 : c ^ 2 < 8 / π) :
    ∃ᶠ n : ℕ in atTop, c * √(n : ℝ) < (prefixCount A n : ℝ) := by
  obtain ⟨q, hq, hmesh⟩ := exists_meshCoeff_lt hc8
  exact frequently_prefixCount_gt_of_mesh A hA hq hc hmesh

/-- Every cofinite additive basis exceeds `c √n` infinitely often for every
`0 ≤ c < √(8/π)`. -/
theorem frequently_prefixCount_gt_of_lt_sqrt (A : Set ℕ) (hA : (A + A)ᶜ.Finite) {c : ℝ}
    (hc : 0 ≤ c) (hlt : c < √(8 / π)) :
    ∃ᶠ n : ℕ in atTop, c * √(n : ℝ) < (prefixCount A n : ℝ) := by
  refine frequently_prefixCount_gt_of_sq_lt A hA hc ?_
  have h8 : (0 : ℝ) ≤ 8 / π := div_nonneg (by norm_num) Real.pi_pos.le
  calc c ^ 2 < √(8 / π) ^ 2 := pow_lt_pow_left₀ hlt hc two_ne_zero
    _ = 8 / π := Real.sq_sqrt h8

end ErdosSwarm.Erdos28

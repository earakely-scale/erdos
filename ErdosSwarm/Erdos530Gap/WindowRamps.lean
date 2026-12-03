import ErdosSwarm.Erdos530Gap.WindowEnergy
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Testing the window count against the endpoint ramps

The square of the difference between the count and its boundary profile gives a
lower bound on the window energy. Its cross term keeps the two actual distances
of each seed point from the endpoints, as in §2 of the large-deficit note.
-/

namespace ErdosSwarm.Erdos530Gap.WindowAnalysis

open MeasureTheory Finset

noncomputable section

theorem position_mem {M a : ℕ} (ha : a ∈ host M) : Row.position M a ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨ha, hM⟩ := mem_Icc.mp ha
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hM' : (a : ℝ) ≤ M := by exact_mod_cast hM
  have hpos : 0 < (M : ℝ) := by linarith
  exact ⟨div_nonneg (by linarith) hpos.le, (div_le_iff₀ hpos).mpr (by linarith)⟩

theorem box_mul_fun (h y : ℝ) (F : ℝ → ℝ) :
    (fun t => box h y t * F t) = (Set.Ioc (y - h) y).indicator F := by
  funext t
  by_cases ht : t ∈ Set.Ioc (y - h) y <;> simp [box, ht]

theorem support_count {M : ℕ} {S : Finset ℕ} (hS : S ⊆ host M) (h : ℝ) :
    Function.support (count M S h) ⊆ Set.Ioc (-h) 1 := by
  intro t ht
  by_contra! hn
  apply ht
  apply sum_eq_zero
  intro a ha
  have hy := position_mem (hS ha)
  exact Set.indicator_of_notMem (fun hi => hn ⟨by linarith [hi.1, hy.1], hi.2.trans hy.2⟩) _

theorem count_sq_interval {M : ℕ} {S : Finset ℕ} (hS : S ⊆ host M) (h : ℝ) :
    (∫ t in - h..1, count M S h t ^ 2) = ∫ t, count M S h t ^ 2 := by
  apply intervalIntegral.integral_eq_integral_of_support_subset
  intro t ht
  apply support_count hS h
  exact fun he => ht (by simp [he])

/-- Integrating a test function against the count amounts to averaging it over
each atom's interval of window starts. -/
theorem count_mul_integral {M : ℕ} {S : Finset ℕ} (hS : S ⊆ host M) {h : ℝ}
    (hh : 0 < h) {F : ℝ → ℝ} (hF : IntervalIntegrable F volume (-h) 1) :
    (∫ t in - h..1, count M S h t * F t) =
      ∑ a ∈ S, ∫ t in (Row.position M a - h)..Row.position M a, F t := by
  have h0 : -h ≤ 1 := by linarith
  rw [intervalIntegral.integral_eq_integral_of_support_subset
    (show Function.support (fun t => count M S h t * F t) ⊆ Set.Ioc (-h) 1 from
      fun t ht => support_count hS h (fun he => ht (by simp [he])))]
  simp only [count, sum_mul]
  have hsub {a : ℕ} (ha : a ∈ S) : Set.Ioc (Row.position M a - h) (Row.position M a) ⊆
      Set.Ioc (-h) 1 := by
    have hy := position_mem (hS ha)
    exact Set.Ioc_subset_Ioc (by linarith [hy.1]) hy.2
  rw [integral_finsetSum S (fun a ha => by
    rw [box_mul_fun]
    exact ((hF.1.mono_set (hsub ha)).integrable_indicator measurableSet_Ioc))]
  apply sum_congr rfl
  intro a _
  rw [box_mul_fun, integral_indicator measurableSet_Ioc,
    intervalIntegral.integral_of_le (sub_le_self _ hh.le)]

def singleRamp (h y : ℝ) : ℝ := max (h - y) 0 ^ 2 / (2 * h)

private def edge (t : ℝ) : ℝ := max (-t) 0

private def profile (h a t : ℝ) : ℝ := 1 - a / h * (edge t + edge (1 - h - t))

@[fun_prop] private lemma continuous_edge : Continuous edge := by unfold edge; fun_prop

@[fun_prop] private lemma continuous_profile (h a : ℝ) : Continuous (profile h a) := by
  unfold profile
  fun_prop

private lemma edge_integral {u v : ℝ} (huv : u ≤ v) (hv : 0 ≤ v) :
    (∫ t in u..v, edge t) = max (-u) 0 ^ 2 / 2 := by
  have right {c : ℝ} (hc : 0 ≤ c) (hcv : c ≤ v) : (∫ t in c..v, edge t) = 0 := by
    calc
      _ = ∫ _t in c..v, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le hcv] at ht
        exact max_eq_right (by linarith [ht.1])
      _ = 0 := by simp
  by_cases hu : 0 ≤ u
  · simp [right hu huv, max_eq_right (neg_nonpos.mpr hu)]
  · have hleft : (∫ t in u..0, edge t) = ∫ t in u..0, -t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le (le_of_not_ge hu)] at ht
      exact max_eq_left (by linarith [ht.2])
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (continuous_edge.intervalIntegrable u 0) (continuous_edge.intervalIntegrable 0 v),
      hleft, right le_rfl hv, intervalIntegral.integral_neg, integral_id,
      max_eq_left (by linarith : 0 ≤ -u)]
    ring

private lemma profile_atom {h : ℝ} (hh : 0 < h) (a : ℝ) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (∫ t in (y - h)..y, profile h a t) = h - a * (singleRamp h y + singleRamp h (1 - y)) := by
  have ref : (∫ t in (y - h)..y, edge (1 - h - t)) =
      ∫ t in (1 - y - h)..(1 - y), edge t := by
    rw [intervalIntegral.integral_comp_sub_left]
    congr 1 <;> ring
  unfold profile singleRamp
  rw [intervalIntegral.integral_sub (by exact intervalIntegrable_const) (by
        apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (continuous_edge.intervalIntegrable _ _)
      (by apply Continuous.intervalIntegrable; fun_prop), ref,
    edge_integral (by linarith) hy.1, edge_integral (by linarith) (by linarith [hy.2])]
  simp only [smul_eq_mul, mul_one]
  rw [show - (y - h) = h - y by ring, show - (1 - y - h) = h - (1 - y) by ring]
  ring

private lemma profile_sq_integral {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1) (a : ℝ) :
    (∫ t in - h..1, profile h a t ^ 2) = 1 + h * (1 - 2 * a + 2 * a ^ 2 / 3) := by
  let F (t : ℝ) := profile h a t ^ 2
  have hF : Continuous F := by dsimp [F]; fun_prop
  have left : (∫ t in - h..0, F t) = h * (1 - a + a ^ 2 / 3) := by
    calc
      _ = ∫ t in - h..0, (1 + (2 * a / h) * t + (a / h) ^ 2 * t ^ 2) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by linarith)] at ht
        simp only [F, profile, edge, max_eq_left (by linarith [ht.2] : 0 ≤ -t),
          max_eq_right (by linarith [ht.2] : -(1 - h - t) ≤ 0)]
        ring
      _ = _ := by
        repeat rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
          (by apply Continuous.intervalIntegrable; fun_prop)]
        rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, integral_id, integral_pow]
        simp only [smul_eq_mul]
        field_simp
        ring
  have middle : (∫ t in (0 : ℝ)..(1 - h), F t) = 1 - h := by
    calc
      _ = ∫ _t in (0 : ℝ)..(1 - h), (1 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by linarith)] at ht
        simp only [F, profile, edge, max_eq_right (by linarith [ht.1] : -t ≤ 0),
          max_eq_right (by linarith [ht.2] : -(1 - h - t) ≤ 0)]
        ring
      _ = _ := by simp
  have symm (t : ℝ) : F t = F (1 - h - t) := by
    simp only [F, profile, show 1 - h - (1 - h - t) = t by ring, add_comm (edge t)]
  have right : (∫ t in (1 - h)..1, F t) = ∫ t in - h..0, F t := by
    calc
      _ = ∫ t in (1 - h)..1, F (1 - h - t) := intervalIntegral.integral_congr fun t _ => symm t
      _ = _ := by rw [intervalIntegral.integral_comp_sub_left]; congr 1 <;> ring
  change (∫ t in - h..1, F t) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable (-h) (1 - h))
    (hF.intervalIntegrable (1 - h) 1), ← intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable (-h) 0) (hF.intervalIntegrable 0 (1 - h)), right, left, middle]
  ring

/-- The one-width missing-difference estimate before summing the five row weights. -/
theorem missingTent_le {M : ℕ} (hM : 0 < M) {S : Finset ℕ} (hS : S ⊆ host M)
    (hsid : IsSidon (S : Set ℕ)) {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1) (a : ℝ) :
    missingTent M S h ≤ S.card / 2 + (M - (S.card : ℝ) ^ 2) * h / 2 +
      (S.card : ℝ) ^ 2 * h ^ 2 / 2 * (1 - 2 * a + 2 * a ^ 2 / 3) +
      S.card * a * ∑ i ∈ S, (singleRamp h (Row.position M i) + singleRamp h (1 - Row.position M i)) := by
  let k : ℝ := S.card
  let C := count M S h
  let B := profile h a
  let R := ∑ i ∈ S, (singleRamp h (Row.position M i) + singleRamp h (1 - Row.position M i))
  have mix : (∫ t in - h..1, C t * B t) = k * h - a * R := by
    rw [count_mul_integral hS hh ((continuous_profile h a).intervalIntegrable _ _)]
    rw [sum_congr rfl (fun i hi => profile_atom hh a (position_mem (hS hi))), sum_sub_distrib,
      sum_const, nsmul_eq_mul, ← mul_sum]
  have hCB : IntervalIntegrable (fun t => C t * B t) volume (-h) 1 := by
    change IntervalIntegrable (fun t => count M S h t * profile h a t) volume (-h) 1
    apply IntervalIntegrable.mul_continuousOn (integrable_count M S h).intervalIntegrable
    exact (continuous_profile h a).continuousOn
  have test := intervalIntegral.integral_nonneg_of_forall (μ := volume) (a := -h) (b := 1)
    (by linarith) (fun t => sq_nonneg (C t - k * h * B t))
  have poly (t : ℝ) : (C t - k * h * B t) ^ 2 = C t ^ 2 - (2 * k * h) * (C t * B t) + (k * h) ^ 2 * B t ^ 2 := by ring
  simp_rw [poly] at test
  rw [intervalIntegral.integral_add
        (((integrable_count_sq M S h).intervalIntegrable).sub (hCB.const_mul _))
        (by apply Continuous.intervalIntegrable; dsimp [B]; fun_prop),
      intervalIntegral.integral_sub (integrable_count_sq M S h).intervalIntegrable (hCB.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, mix,
      count_sq_interval hS, profile_sq_integral hh hh' a] at test
  have energy := energy_add_missing_le hM hS hsid hh
  change missingTent M S h ≤ k / 2 + (M - k ^ 2) * h / 2 + k ^ 2 * h ^ 2 / 2 * (1 - 2 * a + 2 * a ^ 2 / 3) + k * a * R
  apply le_of_mul_le_mul_left (a := 2 * h) _ (by positivity)
  change (∫ t, count M S h t ^ 2) + _ ≤ k * h + _ at energy
  linarith only [test, energy]

end

end ErdosSwarm.Erdos530Gap.WindowAnalysis

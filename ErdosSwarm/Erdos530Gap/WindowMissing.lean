import ErdosSwarm.Erdos530Gap.WindowRamps

/-!
# The weighted missing-difference estimate

Summing the single-width estimate gives the five-window boundary profile. The
mean of this profile is evaluated exactly so the same centered profile can be
used in the local-score estimate.
-/

namespace ErdosSwarm.Erdos530Gap.WindowAnalysis

open Finset MeasureTheory

noncomputable section

def boundary (τ y : ℝ) : ℝ := Row.ramp (y / τ) + Row.ramp ((1 - y) / τ)

/-- Sum a function of window width and ramp factor with the combined weights
of the forward and backward tents. -/
private def weighted (f : ℝ → ℝ → ℝ) : ℝ :=
  (Row.windows.map fun (l, c, a) => (1 + Row.beta) * c * f l a).sum

private lemma weighted_add (f g : ℝ → ℝ → ℝ) :
    weighted (fun l a => f l a + g l a) = weighted f + weighted g := by
  simp only [weighted, Row.windows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

private lemma weighted_mul (r : ℝ) (f : ℝ → ℝ → ℝ) :
    weighted (fun l a => r * f l a) = r * weighted f := by
  simp only [weighted, Row.windows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

private lemma weighted_sum {α : Type*} (S : Finset α) (f : α → ℝ → ℝ → ℝ) :
    weighted (fun l a => ∑ i ∈ S, f i l a) = ∑ i ∈ S, weighted (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [weighted, Row.windows]
  | insert i S hi ih => simp only [sum_insert hi, weighted_add, ih]

private lemma weighted_mono {f g : ℝ → ℝ → ℝ}
    (h : ∀ l a, 0 < l → l ≤ 50 → f l a ≤ g l a) : weighted f ≤ weighted g := by
  simp only [weighted, Row.windows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  gcongr <;> first | apply h <;> norm_num | norm_num [Row.beta]

private lemma weighted_tent (τ : ℝ) (M d : ℕ) :
    weighted (fun l _ => tent (M * (τ * l)) d) = (1 + Row.beta) * Row.weight (d / (τ * M)) := by
  have arg (l : ℝ) : d / ((M : ℝ) * (τ * l)) = (d / (τ * M)) / l := by ring
  simp only [weighted, Row.windows, Row.weight, tent, arg, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  ring

private lemma weighted_ramp (y : ℝ) :
    weighted (fun l a => a * singleRamp l y) = Row.ramp y := by
  simp only [weighted, Row.windows, Row.ramp, singleRamp, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  ring

private lemma singleRamp_scale {τ : ℝ} (hτ : 0 < τ) (l y : ℝ) :
    singleRamp (τ * l) y = τ * singleRamp l (y / τ) := by
  have he : max (τ * l - y) 0 = τ * max (l - y / τ) 0 := by
    rw [mul_max_of_nonneg _ _ hτ.le, mul_zero]
    congr 1
    field_simp
  simp only [singleRamp, he]
  rw [mul_left_comm 2 τ l, div_mul_eq_div_div_swap]
  field_simp

private lemma integral_singleRamp {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1) :
    (∫ t in (0 : ℝ)..1, singleRamp h t) = h ^ 2 / 6 := by
  have hf : Continuous (singleRamp h) := by unfold singleRamp; fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 h)
    (hf.intervalIntegrable h 1)]
  have zero : (∫ t in h..1, singleRamp h t) = 0 := by
    calc
      _ = ∫ _t in h..1, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le hh'] at ht
        simp [singleRamp, max_eq_right (sub_nonpos.mpr ht.1)]
      _ = 0 := by simp
  have left : (∫ t in (0 : ℝ)..h, singleRamp h t) = ∫ t in (0 : ℝ)..h, (h - t) ^ 2 / (2 * h) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hh.le] at ht
    simp [singleRamp, max_eq_left (sub_nonneg.mpr ht.2)]
  rw [zero, add_zero, left, intervalIntegral.integral_div,
    intervalIntegral.integral_comp_sub_left (fun t => t ^ 2), sub_self, sub_zero, integral_pow]
  norm_num
  field_simp
  ring

private lemma weighted_integral (F : ℝ → ℝ → ℝ → ℝ) (hF : ∀ l a, Continuous (F l a)) :
    (∫ y in (0 : ℝ)..1, weighted (fun l a => F l a y)) =
      weighted (fun l a => ∫ y in (0 : ℝ)..1, F l a y) := by
  simp only [weighted, Row.windows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  repeat rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_zero]

theorem boundary_integral {τ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1 / 100) :
    (∫ y in (0 : ℝ)..1, boundary τ y) = τ * (512539084257 / 80000000) := by
  have hcont (l a : ℝ) : Continuous (fun y : ℝ => a * singleRamp l (y / τ)) := by
    unfold singleRamp; fun_prop
  have term (l a : ℝ) (hl : 0 < l) (hl' : l ≤ 50) :
      (∫ y in (0 : ℝ)..1, a * singleRamp l (y / τ)) = τ * (a * l ^ 2 / 6) := by
    have eq (y : ℝ) : a * singleRamp l (y / τ) = (a / τ) * singleRamp (τ * l) y := by
      rw [singleRamp_scale hτ]; field_simp
    simp_rw [eq]
    rw [intervalIntegral.integral_const_mul, integral_singleRamp (mul_pos hτ hl)
      (by nlinarith [mul_le_mul_of_nonneg_left hl' hτ.le])]
    field_simp
  have hr : Continuous (fun y : ℝ => Row.ramp (y / τ)) := by
    unfold Row.ramp Row.windows
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    fun_prop
  have right : (∫ y in (0 : ℝ)..1, Row.ramp ((1 - y) / τ)) =
      ∫ y in (0 : ℝ)..1, Row.ramp (y / τ) := by
    simpa using intervalIntegral.integral_comp_sub_left (fun y : ℝ => Row.ramp (y / τ)) 1
      (a := 0) (b := 1)
  unfold boundary
  rw [intervalIntegral.integral_add (g := fun y : ℝ => Row.ramp ((1 - y) / τ)) (hr.intervalIntegrable _ _)
      (by exact (hr.comp (show Continuous (fun y : ℝ => 1 - y) by fun_prop)).intervalIntegrable _ _), right]
  simp_rw [← weighted_ramp, weighted_integral (fun l a y => a * singleRamp l (y / τ)) hcont]
  simp only [weighted, Row.windows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  simp (disch := norm_num) only [term]
  norm_num [Row.beta]; ring

/-- The five-width sum, with the position-dependent term still evaluated on the seed. -/
theorem missing_le {M : ℕ} (hM : 0 < M) {S : Finset ℕ} (hS : S ⊆ host M)
    (hsid : IsSidon (S : Set ℕ)) {τ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1 / 100) :
    Row.missing M τ S ≤ (S.card : ℝ) / 2 * (70623 / 625) +
      (M - (S.card : ℝ) ^ 2) * τ / 2 * (18785187 / 20000) +
      (S.card : ℝ) ^ 2 * τ ^ 2 * (-48340875795333 / 16000000000) +
      S.card * τ * ∑ i ∈ S, boundary τ (Row.position M i) := by
  let k : ℝ := S.card
  let R (i : ℕ) (l a : ℝ) := a * singleRamp l (Row.position M i / τ) +
    a * singleRamp l ((1 - Row.position M i) / τ)
  have per (l a : ℝ) (hl : 0 < l) (hl' : l ≤ 50) :
      missingTent M S (τ * l) ≤ k / 2 * 1 + (M - k ^ 2) * τ / 2 * l +
        k ^ 2 * τ ^ 2 * (l ^ 2 / 2 * (1 - 2 * a + 2 * a ^ 2 / 3)) + k * τ * (∑ i ∈ S, R i l a) := by
    have H := missingTent_le hM hS hsid (mul_pos hτ hl)
      (by nlinarith [mul_le_mul_of_nonneg_left hl' hτ.le]) a
    have he : k * a * (∑ i ∈ S, (singleRamp (τ * l) (Row.position M i) +
        singleRamp (τ * l) (1 - Row.position M i))) = k * τ * (∑ i ∈ S, R i l a) := by
      simp only [mul_sum, singleRamp_scale hτ, R]
      apply sum_congr rfl
      intros; ring
    change missingTent M S (τ * l) ≤ k / 2 + (_ - k ^ 2) * _ / 2 + k ^ 2 * _ / 2 * _ + k * a * _ at H
    rw [he] at H
    linarith only [H]
  have lhs : weighted (fun l _ => missingTent M S (τ * l)) = Row.missing M τ S := by
    unfold missingTent Row.missing
    rw [weighted_sum]
    exact sum_congr rfl fun _ _ => weighted_tent _ _ _
  have H := weighted_mono per
  rw [lhs] at H
  simp only [weighted_add, weighted_mul, weighted_sum] at H
  have hR (i : ℕ) : weighted (R i) = boundary τ (Row.position M i) := by
    simp only [R, weighted_add, weighted_ramp, boundary]
  simp_rw [hR] at H
  norm_num [weighted, Row.windows, Row.beta, k] at H
  linarith only [H]

end

end ErdosSwarm.Erdos530Gap.WindowAnalysis

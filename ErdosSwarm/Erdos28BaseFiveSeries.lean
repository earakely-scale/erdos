import ErdosSwarm.Erdos28BaseFiveRenewal
import ErdosSwarm.Erdos28DigitLogExponent
import ErdosSwarm.Erdos28DigitPolynomialGrowth
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# The base-five exponent for the digits `{0, 1, 3}` as a convergent series (Erdős #28)

Write `(A, B)` for the carry pair `baseFivePair k n` and `V = A + B`. With
`θ = A/(A+B)` and `v = θ(1 - θ)`, put `g(A, B) = log (2(2 + v)(3 + 4v)) / 5`.
Prepending a high digit `r < 5` multiplies `V` by the five carry mixtures, so
`∑_r log V(step_r p) = 5 log V(p) + 5 g(p)` exactly. Averaging over a block, the mean of
`log V` at length `k` is the sum of the first `k` carry means of `g`. By the renewal formula
(`Erdos28BaseFiveRenewal`) and Cesàro, `(mean log V)/k` tends to `(2/5) ∑' j, u_j`, where
`u_j = (R^[j] g)(1, 0)` and `R` is `baseFiveSuffixOp`.

The ordinary count `A` differs from `V` by a bounded mean: with `δ = log (V/A)`, a digit `0`,
`1` or `2` raises `δ` by at most `log 2`, and the digits `3` and `4` reset it to `0`. So the
mean of `δ` at length `k` is at most `(3/2) log 2`. Then Fekete's limit
`tendsto_digitBlockLogMean_div` identifies

`digitLogExponent 5 {0, 1, 3} · log 5 = (2/5) ∑' j, u_j`,

and the renewal tail bound gives, for every depth `m`, with `S_m = (2/5) ∑_{j<m} u_j`,

`S_m + (3/5)^m log 12 / 5 ≤ τ · log 5 ≤ S_m + (3/5)^m log 18 / 5`.

This is the series proved on paper in `experiments/erdos28/base-five-exponent/`.
-/

namespace ErdosSwarm.Erdos28Windows

open AdditiveCombinatorics Filter Finset
open scoped Topology

/-- The share `θ = a / (a + b)` of the ordinary count in the carry pair `(a, b)`. -/
noncomputable def baseFiveShare (p : ℕ × ℕ) : ℝ :=
  (p.1 : ℝ) / ((p.1 : ℝ) + p.2)

/-- The mean log increment `g = log (2(2 + v)(3 + 4v)) / 5` with `v = θ(1 - θ)`. -/
noncomputable def baseFiveLogGain (p : ℕ × ℕ) : ℝ :=
  Real.log (2 * (2 + baseFiveShare p * (1 - baseFiveShare p)) *
    (3 + 4 * (baseFiveShare p * (1 - baseFiveShare p)))) / 5

theorem baseFiveShare_mem_Icc (p : ℕ × ℕ) : baseFiveShare p ∈ Set.Icc (0 : ℝ) 1 := by
  unfold baseFiveShare
  rcases Nat.eq_zero_or_pos (p.1 + p.2) with h | h
  · have h1 : p.1 = 0 := by omega
    have h2 : p.2 = 0 := by omega
    simp [h1, h2]
  · have hpos : (0 : ℝ) < (p.1 : ℝ) + p.2 := by exact_mod_cast h
    have h2 : (0 : ℝ) ≤ p.2 := Nat.cast_nonneg _
    exact ⟨by positivity, (div_le_one hpos).mpr (by linarith)⟩

theorem baseFiveShare_scaleInvariant : BaseFiveScaleInvariant baseFiveShare := by
  intro c a b hc
  have hc' : (c : ℝ) ≠ 0 := by positivity
  simp only [baseFiveShare, Nat.cast_mul]
  rw [← mul_add, mul_div_mul_left _ _ hc']

theorem baseFiveLogGain_scaleInvariant : BaseFiveScaleInvariant baseFiveLogGain := by
  intro c a b hc
  simp only [baseFiveLogGain, baseFiveShare_scaleInvariant c a b hc]

/-- The increment lies between `log 12 / 5` and `log 18 / 5` at every carry pair. -/
theorem baseFiveLogGain_mem (p : ℕ × ℕ) :
    baseFiveLogGain p ∈ Set.Icc (Real.log 12 / 5) (Real.log 18 / 5) := by
  obtain ⟨h0, h1⟩ := baseFiveShare_mem_Icc p
  unfold baseFiveLogGain
  set θ := baseFiveShare p
  have hu : 0 ≤ θ * (1 - θ) := mul_nonneg h0 (by linarith)
  have hu' : θ * (1 - θ) ≤ 1 / 4 := by nlinarith [sq_nonneg (θ - 1 / 2)]
  constructor
  · exact div_le_div_of_nonneg_right (Real.log_le_log (by norm_num) (by nlinarith)) (by norm_num)
  · exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by nlinarith)) (by norm_num)

/-- Sum over the next length by the high digit. -/
theorem sum_baseFivePair_succ {β : Type*} [AddCommMonoid β] (F : ℕ × ℕ → β) (k : ℕ) :
    ∑ n ∈ range (5 ^ (k + 1)), F (baseFivePair (k + 1) n) =
      ∑ n ∈ range (5 ^ k), ∑ r ∈ range 5, F (baseFiveStep r (baseFivePair k n)) := by
  rw [pow_succ' 5 k, sum_range_mul_radix, sum_comm]
  exact sum_congr rfl fun n hn => sum_congr rfl fun r hr =>
    congrArg F (baseFivePair_succ (mem_range.mp hn) (mem_range.mp hr))

/-- The logarithm of the total count `V = A + B`. -/
noncomputable def baseFiveLogTotal (p : ℕ × ℕ) : ℝ :=
  Real.log ((p.1 : ℝ) + p.2)

private theorem five_factor_identity {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    (a + 2 * b) * (3 * a + b) * (a + 3 * b) * (2 * a + b) * (2 * a + 2 * b) =
      (a + b) ^ 5 * (2 * (2 + a / (a + b) * (1 - a / (a + b))) *
        (3 + 4 * (a / (a + b) * (1 - a / (a + b))))) := by
  have hV : a + b ≠ 0 := by positivity
  field_simp
  ring

/-- Prepending a high digit multiplies `V` by the five carry mixtures. -/
theorem sum_baseFiveLogTotal_step {p : ℕ × ℕ} (hp : 0 < p.1) :
    ∑ r ∈ range 5, baseFiveLogTotal (baseFiveStep r p) =
      5 * baseFiveLogTotal p + 5 * baseFiveLogGain p := by
  obtain ⟨a, b⟩ := p
  have ha : (0 : ℝ) < a := by exact_mod_cast hp
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  simp only [sum_range_succ, sum_range_zero, zero_add, baseFiveLogTotal, baseFiveLogGain,
    baseFiveShare, baseFiveStep]
  push_cast
  have hQ : 0 < 2 * (2 + a / (a + b) * (1 - a / (a + b) : ℝ)) *
      (3 + 4 * (a / (a + b) * (1 - a / (a + b)))) := by
    have h0 : 0 ≤ (a : ℝ) / (a + b) := by positivity
    have h1 : (a : ℝ) / (a + b) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have : 0 ≤ (a : ℝ) / (a + b) * (1 - a / (a + b)) := mul_nonneg h0 (by linarith)
    positivity
  have key := congrArg Real.log (five_factor_identity ha hb)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) hQ.ne', Real.log_pow] at key
  simp only [add_zero] at key ⊢
  push_cast at key
  rw [show (2 * (a : ℝ) + b + a) = 3 * a + b by ring, show ((a : ℝ) + 2 * b + b) = a + 3 * b by ring]
  linarith

/-- The mean of `log V` over all targets of length `k`. -/
noncomputable def baseFiveLogTotalMean (k : ℕ) : ℝ :=
  (∑ n ∈ range (5 ^ k), baseFiveLogTotal (baseFivePair k n)) / (5 : ℝ) ^ k

private theorem pair_fst_pos {k n : ℕ} (hn : n < 5 ^ k) : 0 < (baseFivePair k n).1 :=
  one_le_sumRep_digitBlock (by decide : 0 < 5) (by decide) hn

theorem baseFiveLogTotalMean_succ (k : ℕ) :
    baseFiveLogTotalMean (k + 1) =
      baseFiveLogTotalMean k + baseFiveCarryMean baseFiveLogGain k := by
  have split : ∑ n ∈ range (5 ^ (k + 1)), baseFiveLogTotal (baseFivePair (k + 1) n) =
      ∑ n ∈ range (5 ^ k), (5 * baseFiveLogTotal (baseFivePair k n) +
        5 * baseFiveLogGain (baseFivePair k n)) := by
    rw [sum_baseFivePair_succ]
    exact sum_congr rfl fun n hn => sum_baseFiveLogTotal_step (pair_fst_pos (mem_range.mp hn))
  unfold baseFiveLogTotalMean baseFiveCarryMean
  rw [split, sum_add_distrib, ← mul_sum, ← mul_sum, pow_succ]
  field_simp

/-- The mean of `log V` is the sum of the first `k` carry means of the increment. -/
theorem baseFiveLogTotalMean_eq_sum (k : ℕ) :
    baseFiveLogTotalMean k = ∑ i ∈ range k, baseFiveCarryMean baseFiveLogGain i := by
  induction k with
  | zero => simp [baseFiveLogTotalMean, baseFiveLogTotal, baseFivePair_zero]
  | succ k ih => rw [baseFiveLogTotalMean_succ, ih, sum_range_succ]

/-- The log ratio `δ = log (V / A)` of the total to the ordinary count. -/
noncomputable def baseFiveLogRatio (p : ℕ × ℕ) : ℝ :=
  Real.log (((p.1 : ℝ) + p.2) / p.1)

private theorem logRatio_nonneg {p : ℕ × ℕ} (hp : 0 < p.1) : 0 ≤ baseFiveLogRatio p := by
  have ha : (0 : ℝ) < p.1 := by exact_mod_cast hp
  have hb : (0 : ℝ) ≤ p.2 := Nat.cast_nonneg _
  exact Real.log_nonneg ((one_le_div ha).mpr (by linarith))

private theorem logRatio_step_le {p : ℕ × ℕ} (hp : 0 < p.1) {r : ℕ} (hr : r < 3) :
    baseFiveLogRatio (baseFiveStep r p) ≤ Real.log 2 + baseFiveLogRatio p := by
  obtain ⟨a, b⟩ := p
  have ha : (0 : ℝ) < a := by exact_mod_cast hp
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  unfold baseFiveLogRatio
  rw [← Real.log_mul two_ne_zero (by positivity), mul_div_assoc']
  interval_cases r <;> simp only [baseFiveStep] <;> push_cast <;>
    refine Real.log_le_log (by positivity) ?_ <;>
    rw [div_le_div_iff₀ (by positivity) ha] <;> nlinarith [mul_nonneg ha.le hb, mul_nonneg hb hb]

private theorem logRatio_step_reset {p : ℕ × ℕ} (hp : 0 < p.1) {r : ℕ} (hr : r = 3 ∨ r = 4) :
    baseFiveLogRatio (baseFiveStep r p) = 0 := by
  obtain ⟨a, b⟩ := p
  have ha : (0 : ℝ) < a := by exact_mod_cast hp
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  unfold baseFiveLogRatio
  rcases hr with rfl | rfl <;> simp only [baseFiveStep] <;> push_cast <;>
    rw [add_zero, div_self (by positivity), Real.log_one]

private theorem sum_logRatio_step_le {p : ℕ × ℕ} (hp : 0 < p.1) :
    ∑ r ∈ range 5, baseFiveLogRatio (baseFiveStep r p) ≤ 3 * (Real.log 2 + baseFiveLogRatio p) := by
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [logRatio_step_reset hp (Or.inl rfl), logRatio_step_reset hp (Or.inr rfl)]
  have h0 := logRatio_step_le hp (by norm_num : 0 < 3)
  have h1 := logRatio_step_le hp (by norm_num : 1 < 3)
  have h2 := logRatio_step_le hp (by norm_num : 2 < 3)
  linarith

/-- The mean of `δ = log (V / A)` over all targets of length `k`. -/
noncomputable def baseFiveLogRatioMean (k : ℕ) : ℝ :=
  (∑ n ∈ range (5 ^ k), baseFiveLogRatio (baseFivePair k n)) / (5 : ℝ) ^ k

theorem baseFiveLogRatioMean_nonneg (k : ℕ) : 0 ≤ baseFiveLogRatioMean k := by
  unfold baseFiveLogRatioMean
  exact div_nonneg (sum_nonneg fun n hn => logRatio_nonneg (pair_fst_pos (mem_range.mp hn)))
    (by positivity)

/-- The mean log ratio stays below the fixed point `(3/2) log 2` of `x ↦ (3/5)(log 2 + x)`. -/
theorem baseFiveLogRatioMean_le (k : ℕ) : baseFiveLogRatioMean k ≤ (3 / 2) * Real.log 2 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  induction k with
  | zero =>
    simp only [baseFiveLogRatioMean, pow_zero, range_one, sum_singleton, baseFivePair_zero,
      baseFiveLogRatio, div_one]
    norm_num
    positivity
  | succ k ih =>
    have step : ∑ n ∈ range (5 ^ (k + 1)), baseFiveLogRatio (baseFivePair (k + 1) n) ≤
        ∑ n ∈ range (5 ^ k), 3 * (Real.log 2 + baseFiveLogRatio (baseFivePair k n)) := by
      rw [sum_baseFivePair_succ]
      exact sum_le_sum fun n hn => sum_logRatio_step_le (pair_fst_pos (mem_range.mp hn))
    rw [← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at step
    unfold baseFiveLogRatioMean at ih ⊢
    have h5 : (0 : ℝ) < 5 ^ k := by positivity
    rw [div_le_iff₀ h5] at ih
    rw [div_le_iff₀ (by positivity), show (5 : ℝ) ^ (k + 1) = 5 * 5 ^ k from pow_succ' 5 k]
    push_cast at step
    linarith

/-- The ordinary block log mean is the mean of `log V` minus the mean of `log (V / A)`. -/
theorem digitBlockLogMean_baseFive_eq (k : ℕ) :
    digitBlockLogMean 5 {0, 1, 3} k = baseFiveLogTotalMean k - baseFiveLogRatioMean k := by
  unfold digitBlockLogMean baseFiveLogTotalMean baseFiveLogRatioMean
  rw [← sub_div, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun n hn => ?_
  have hn := mem_range.mp hn
  have ha : (0 : ℝ) < (baseFivePair k n).1 := by exact_mod_cast pair_fst_pos hn
  have hb : (0 : ℝ) ≤ (baseFivePair k n).2 := Nat.cast_nonneg _
  rw [sumRep_digitFamily_eq_block_of_lt (by decide) (by decide) hn]
  unfold baseFiveLogTotal baseFiveLogRatio
  rw [Real.log_div (by positivity) ha.ne']
  simp [baseFivePair]

/-- The limit of the suffix series for the increment `g`. -/
theorem tendsto_digitBlockLogMean_baseFive_div :
    Tendsto (fun k : ℕ => digitBlockLogMean 5 {0, 1, 3} k / k) atTop
      (𝓝 ((2 / 5) * ∑' j, baseFiveSuffixTerm baseFiveLogGain j)) := by
  have hb : ∀ p : ℕ × ℕ, 0 < p.1 → baseFiveLogGain p ∈ Set.Icc (Real.log 12 / 5)
      (Real.log 18 / 5) := fun p _ => baseFiveLogGain_mem p
  have hmean := (tendsto_baseFiveCarryMean baseFiveLogGain_scaleInvariant hb).cesaro
  have hratio : Tendsto (fun k : ℕ => baseFiveLogRatioMean k / k) atTop (𝓝 0) := by
    have hc := tendsto_const_div_atTop_nhds_zero_nat ((3 / 2) * Real.log 2)
    refine squeeze_zero (fun k => div_nonneg (baseFiveLogRatioMean_nonneg k) (Nat.cast_nonneg k))
      (fun k => div_le_div_of_nonneg_right (baseFiveLogRatioMean_le k) (Nat.cast_nonneg k)) hc
  have h := hmean.sub hratio
  rw [sub_zero] at h
  refine h.congr fun k => ?_
  rw [digitBlockLogMean_baseFive_eq, baseFiveLogTotalMean_eq_sum]
  ring

/-- **The series.** `τ · log 5 = (2/5) ∑' j, (R^[j] g)(1, 0)` for `τ = digitLogExponent 5 {0, 1, 3}`. -/
theorem digitLogExponent_baseFive_mul_log_eq :
    digitLogExponent 5 {0, 1, 3} * Real.log 5 =
      (2 / 5) * ∑' j, baseFiveSuffixTerm baseFiveLogGain j := by
  have hlog : Real.log 5 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hF := (tendsto_digitBlockLogMean_div (q := 5) (D := {0, 1, 3}) (by norm_num) (by decide)
    (by decide)).mul_const (Real.log 5)
  have hF' : Tendsto (fun k : ℕ => digitBlockLogMean 5 {0, 1, 3} k / k) atTop
      (𝓝 (digitLogExponent 5 {0, 1, 3} * Real.log 5)) := by
    refine hF.congr fun k => ?_
    push_cast
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hlog]
  exact tendsto_nhds_unique hF' tendsto_digitBlockLogMean_baseFive_div

/-- **The enclosure at every depth.** With `S_m = (2/5) ∑_{j<m} u_j`,
`S_m + (3/5)^m log 12 / 5 ≤ τ · log 5 ≤ S_m + (3/5)^m log 18 / 5`. -/
theorem digitLogExponent_baseFive_mul_log_mem (m : ℕ) :
    digitLogExponent 5 {0, 1, 3} * Real.log 5 ∈ Set.Icc
      ((2 / 5) * ∑ j ∈ range m, baseFiveSuffixTerm baseFiveLogGain j +
        (3 / 5 : ℝ) ^ m * (Real.log 12 / 5))
      ((2 / 5) * ∑ j ∈ range m, baseFiveSuffixTerm baseFiveLogGain j +
        (3 / 5 : ℝ) ^ m * (Real.log 18 / 5)) := by
  rw [digitLogExponent_baseFive_mul_log_eq]
  exact baseFiveSuffixSeries_mem (fun p _ => baseFiveLogGain_mem p) m

end ErdosSwarm.Erdos28Windows

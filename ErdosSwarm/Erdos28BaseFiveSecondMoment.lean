import ErdosSwarm.Erdos28BaseFiveEnergy
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Second-moment growth for the base-five digits `{0, 1, 3}`

Let `M(X)` be the sum of the squared ordered representation counts below `X`,
and let `ρ = (19 + √281) / 2`. In the recurrence for block energy `E` and
overlap `H`, the combination `E + ((ρ - 15) / 2) * H` grows by exactly `ρ`
at every digit. Comparing the energy with the moments at adjacent powers of
five then gives the exponent `log ρ / log 5` at every natural cutoff.
-/

namespace ErdosSwarm.Erdos28Windows

open AdditiveCombinatorics Filter Finset
open scoped Topology

local notation "ρ" => ((19 + Real.sqrt 281) / 2 : ℝ)

/-- Sum of the squared ordered representation counts below the cutoff `X`. -/
noncomputable def baseFiveSecondMoment (X : ℕ) : ℕ :=
  ∑ n ∈ range X, sumRep (digitFamily 5 {0, 1, 3}) n ^ 2

private theorem root_bounds : 17 < ρ ∧ ρ < 18 := by
  have hlo : (15 : ℝ) < Real.sqrt 281 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hhi : Real.sqrt 281 < 17 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  constructor <;> linarith

private theorem root_pos : 0 < ρ := lt_trans (by norm_num) root_bounds.1

private theorem weighted_energy_eq_power (k : ℕ) :
    (baseFiveEnergy k : ℝ) + ((ρ - 15) / 2) * baseFiveOverlap k = ρ ^ k := by
  have hroot : ρ ^ 2 = 19 * ρ - 20 := by
    nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (281 : ℝ))]
  have step (E H : ℝ) : (15 * E + 20 * H) + ((ρ - 15) / 2) * (2 * E + 4 * H) =
      ρ * (E + ((ρ - 15) / 2) * H) := by
    linear_combination (-H / 2) * hroot
  induction k with
  | zero => simp [baseFiveEnergy_zero, baseFiveOverlap_zero]
  | succ k ih =>
    rw [baseFiveEnergy_succ, baseFiveOverlap_succ, pow_succ', ← ih]
    push_cast
    exact step _ _

private theorem energy_power_bounds (k : ℕ) :
    (baseFiveEnergy k : ℝ) ≤ ρ ^ k ∧ ρ ^ k ≤ 2 * (baseFiveEnergy k : ℝ) := by
  have hover : 2 * baseFiveOverlap k ≤ baseFiveEnergy k := by
    cases k with
    | zero => simp [baseFiveOverlap_zero, baseFiveEnergy_zero]
    | succ k => rw [baseFiveOverlap_succ, baseFiveEnergy_succ]; omega
  have hH := Nat.cast_nonneg (α := ℝ) (baseFiveOverlap k)
  have hcast : (2 : ℝ) * baseFiveOverlap k ≤ baseFiveEnergy k := by exact_mod_cast hover
  rw [← weighted_energy_eq_power]
  refine ⟨le_add_of_nonneg_right (mul_nonneg (by linarith [root_bounds.1]) hH), ?_⟩
  have hweight : (ρ - 15) / 2 ≤ 2 := by linarith [root_bounds.2]
  linarith [mul_le_mul_of_nonneg_right hweight hH]

private theorem prefix_lower (k : ℕ) :
    (1 / 36 : ℝ) * ρ ^ k ≤ baseFivePrefixSq k := by
  cases k with
  | zero =>
    have hzero : sumRep (digitFamily 5 {0, 1, 3}) 0 = 1 := by
      rw [sumRep_digitFamily_eq_block_of_lt (k := 0) (by decide) (by decide) (by decide),
        ← cnt_eq_sumRep]
      decide
    simp only [baseFivePrefixSq, pow_zero, sum_range_one, hzero, one_pow, Nat.cast_one, mul_one]
    norm_num
  | succ k =>
    have hp : (baseFiveEnergy k : ℝ) ≤ baseFivePrefixSq (k + 1) := by
      exact_mod_cast (baseFivePrefixSq_energy_bounds k).2
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_left root_bounds.2.le (pow_nonneg root_pos.le k),
      (energy_power_bounds k).2]

/-- For every positive cutoff the moment lies between `ρ^⌊log₅ X⌋ / 36` and
`18 * ρ^⌊log₅ X⌋`. -/
theorem baseFiveSecondMoment_bounds (X : ℕ) (hX : 0 < X) :
    (1 / 36 : ℝ) * ρ ^ Nat.log 5 X ≤ baseFiveSecondMoment X ∧
      (baseFiveSecondMoment X : ℝ) ≤ 18 * ρ ^ Nat.log 5 X := by
  let k := Nat.log 5 X
  have mono : Monotone baseFiveSecondMoment :=
    fun _ _ h => sum_le_sum_of_subset (range_mono h)
  have hlo : baseFivePrefixSq k ≤ baseFiveSecondMoment X :=
    mono (Nat.pow_log_le_self 5 hX.ne')
  have hhi : baseFiveSecondMoment X ≤ baseFivePrefixSq (k + 1) :=
    mono (Nat.lt_pow_succ_log_self (by decide : 1 < 5) X).le
  refine ⟨(prefix_lower k).trans (by exact_mod_cast hlo), ?_⟩
  calc
    (baseFiveSecondMoment X : ℝ) ≤ baseFiveEnergy (k + 1) := by
      exact_mod_cast hhi.trans (baseFivePrefixSq_energy_bounds (k + 1)).1
    _ ≤ ρ ^ (k + 1) := (energy_power_bounds _).1
    _ ≤ 18 * ρ ^ k := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right root_bounds.2.le (pow_nonneg root_pos.le k)

private theorem tendsto_log_scaled_power (c : ℝ) (hc : 0 < c) :
    Tendsto (fun X : ℕ => Real.log (c * ρ ^ Nat.log 5 X) / Real.log X) atTop
      (𝓝 (Real.log ρ / Real.log 5)) := by
  have hlog : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hbase : Tendsto (fun X : ℕ => Real.logb 5 X) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hfloor : Tendsto (fun X : ℕ => (Nat.log 5 X : ℝ) / Real.logb 5 X) atTop (𝓝 1) := by
    simpa only [Function.comp_def, ← Nat.cast_ofNat (R := ℝ) (n := 5),
      Real.natFloor_logb_natCast] using tendsto_nat_floor_div_atTop.comp hbase
  have hlim := (hlog.const_div_atTop (Real.log c)).add (hfloor.mul_const (Real.log ρ / Real.log 5))
  rw [one_mul, zero_add] at hlim
  refine hlim.congr fun X => ?_
  rw [Real.log_mul hc.ne' (pow_pos root_pos _).ne', Real.log_pow, add_div]
  rw [Real.logb, div_div_eq_mul_div]
  field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 5)).ne']

/-- The logarithmic growth exponent of the second moment along all natural cutoffs. -/
theorem tendsto_log_baseFiveSecondMoment_div_log :
    Tendsto (fun X : ℕ => Real.log (baseFiveSecondMoment X) / Real.log X) atTop
      (𝓝 (Real.log ρ / Real.log 5)) := by
  have hb : ∀ᶠ X : ℕ in atTop,
      Real.log ((1 / 36 : ℝ) * ρ ^ Nat.log 5 X) / Real.log X ≤
        Real.log (baseFiveSecondMoment X) / Real.log X ∧
      Real.log (baseFiveSecondMoment X) / Real.log X ≤
        Real.log (18 * ρ ^ Nat.log 5 X) / Real.log X := by
    filter_upwards [eventually_gt_atTop (1 : ℕ)] with X hX
    obtain ⟨hl, hu⟩ := baseFiveSecondMoment_bounds X (by omega)
    have hpos := mul_pos (by norm_num : 0 < (1 / 36 : ℝ)) (pow_pos root_pos (Nat.log 5 X))
    have hden := (Real.log_pos (Nat.one_lt_cast.mpr hX)).le
    exact ⟨div_le_div_of_nonneg_right (Real.log_le_log hpos hl) hden,
      div_le_div_of_nonneg_right (Real.log_le_log (hpos.trans_le hl) hu) hden⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_log_scaled_power _ (by norm_num)) (tendsto_log_scaled_power _ (by norm_num))
    (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

/-- The second-moment exponent lies strictly between one and two. -/
theorem baseFiveSecondMoment_exponent_mem :
    Real.log ρ / Real.log 5 ∈ Set.Ioo 1 2 := by
  have hden := Real.log_pos (by norm_num : (1 : ℝ) < 5)
  refine ⟨(one_lt_div hden).2 (Real.log_lt_log (by norm_num) (by linarith [root_bounds.1])),
    (div_lt_iff₀ hden).2 ?_⟩
  calc
    Real.log ρ < Real.log ((5 : ℝ) ^ 2) :=
      Real.log_lt_log root_pos (by linarith [root_bounds.2])
    _ = 2 * Real.log 5 := by simp only [Real.log_pow, Nat.cast_ofNat]

end ErdosSwarm.Erdos28Windows

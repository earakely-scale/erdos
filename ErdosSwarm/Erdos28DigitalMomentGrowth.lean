import ErdosSwarm.Erdos28DigitalMoments
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Growth of representation moments for the digital basis

For a positive integer `p`, the Cantor summands alone contribute
`(2 + 2^p)^k` to the moment below `4^k`. Doubling the Cantor set gives the
same contribution on the even indices of a doubled prefix. The mixed pairs
have bounded multiplicity, so the moment of the whole basis has the same
growth exponent. Comparing adjacent powers of four extends the bounds to
every positive cutoff.
-/

namespace ErdosSwarm.Erdos28

open AdditiveCombinatorics Filter Finset
open scoped Topology

local notation "C" => radixCantor
local notation "D" => (fun x : ℕ => 2 * x) '' radixCantor

/-- Sum of the `p`-th powers of the ordered representation counts below `X`. -/
noncomputable def digitalBasisMoment (p X : ℕ) : ℕ :=
  ∑ n ∈ range X, sumRep digitalBasis n ^ p

private theorem digitalBasisMoment_mono (p : ℕ) : Monotone (digitalBasisMoment p) :=
  fun _ _ h => sum_le_sum_of_subset (range_mono h)

/-- Bound the mixed contribution by three, then take the maximum of the
two unmixed counts and one before raising to the power `p`. -/
private theorem sumRep_digitalBasis_pow_le (n p : ℕ) :
    sumRep digitalBasis n ^ p ≤ 5 ^ p * (sumRep C n ^ p + sumRep D n ^ p + 1) := by
  classical
  have hcount : sumRep digitalBasis n ≤ sumRep C n + sumRep D n + 3 := by
    have h := rep_count_identity n
    split_ifs at h <;> omega
  let m := max (max (sumRep C n) (sumRep D n)) 1
  have hm : sumRep C n + sumRep D n + 3 ≤ 5 * m := by dsimp [m]; omega
  have hmono : Monotone (fun x : ℕ => x ^ p) := fun _ _ h => Nat.pow_le_pow_left h p
  calc
    _ ≤ (5 * m) ^ p := hmono (hcount.trans hm)
    _ = 5 ^ p * max (max (sumRep C n ^ p) (sumRep D n ^ p)) 1 := by
      simp only [mul_pow, m, hmono.map_max, one_pow]
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

private theorem digitalBasisMoment_pow_four_le (p k : ℕ) (hp : 0 < p) :
    digitalBasisMoment p (4 ^ k) ≤ 3 * 5 ^ p * (2 + 2 ^ p) ^ k := by
  have hC := sum_pow_sumRep_radixCantor_pow_four p k hp
  have hD : (∑ n ∈ range (4 ^ k), sumRep D n ^ p) ≤ (2 + 2 ^ p) ^ k := calc
    _ ≤ ∑ n ∈ range (2 * 4 ^ k), sumRep D n ^ p := sum_le_sum_of_subset (range_mono (by omega))
    _ = _ := (sum_pow_sumRep_double_radixCantor p _ hp).trans hC
  have hfour : 4 ^ k ≤ (2 + 2 ^ p) ^ k := by
    have htwo : 2 ^ 1 ≤ (2 : ℕ) ^ p := Nat.pow_le_pow_right (by decide) hp
    exact Nat.pow_le_pow_left (by omega) k
  calc
    digitalBasisMoment p (4 ^ k) ≤
        ∑ n ∈ range (4 ^ k), 5 ^ p * (sumRep C n ^ p + sumRep D n ^ p + 1) :=
      sum_le_sum fun n _ => sumRep_digitalBasis_pow_le n p
    _ = 5 ^ p * ((2 + 2 ^ p) ^ k + (∑ n ∈ range (4 ^ k), sumRep D n ^ p) + 4 ^ k) := by
      simp only [← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_id,
        mul_one, hC]
    _ ≤ 5 ^ p * ((2 + 2 ^ p) ^ k + (2 + 2 ^ p) ^ k + (2 + 2 ^ p) ^ k) := by gcongr
    _ = _ := by ring

/-- Two-sided bounds at every positive cutoff, with an explicit multiplier
`3 * 5^p * (2 + 2^p)` independent of the cutoff. -/
theorem digitalBasisMoment_bounds (p X : ℕ) (hp : 0 < p) (hX : 0 < X) :
    (2 + 2 ^ p) ^ Nat.log 4 X ≤ digitalBasisMoment p X ∧
      digitalBasisMoment p X ≤ 3 * 5 ^ p * (2 + 2 ^ p) * (2 + 2 ^ p) ^ Nat.log 4 X := by
  let k := Nat.log 4 X
  have hlo : 4 ^ k ≤ X := Nat.pow_log_le_self 4 hX.ne'
  have hhi : X ≤ 4 ^ (k + 1) := (Nat.lt_pow_succ_log_self (by decide) X).le
  refine ⟨(pow_le_sum_pow_sumRep_digitalBasis_pow_four p k hp).trans (digitalBasisMoment_mono p hlo),
    ?_⟩
  calc
    digitalBasisMoment p X ≤ digitalBasisMoment p (4 ^ (k + 1)) := digitalBasisMoment_mono p hhi
    _ ≤ 3 * 5 ^ p * (2 + 2 ^ p) ^ (k + 1) := digitalBasisMoment_pow_four_le p _ hp
    _ = _ := by rw [pow_succ']; ac_rfl

/-- Dividing the logarithm of the moment by the logarithm of the cutoff
recovers the base-four exponent at all positive orders. -/
theorem tendsto_log_digitalBasisMoment_div_log (p : ℕ) (hp : 0 < p) :
    Tendsto (fun X : ℕ => Real.log (digitalBasisMoment p X) / Real.log X) atTop
      (𝓝 (Real.log (2 + 2 ^ p : ℕ) / Real.log 4)) := by
  let b : ℕ := 2 + 2 ^ p
  let K : ℕ := 3 * 5 ^ p * b
  have hb : 0 < (b : ℝ) := by dsimp [b]; positivity
  have hK : 0 < (K : ℝ) := by dsimp [K, b]; positivity
  have hlog : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hbase : Tendsto (fun X : ℕ => Real.logb 4 X) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hfloor : Tendsto (fun X : ℕ => (Nat.log 4 X : ℝ) / Real.logb 4 X) atTop (𝓝 1) := by
    simpa only [Function.comp_def, ← Nat.cast_ofNat (R := ℝ) (n := 4),
      Real.natFloor_logb_natCast] using tendsto_nat_floor_div_atTop.comp hbase
  let main (X : ℕ) := (Nat.log 4 X : ℝ) * Real.log b / Real.log X
  have hmain : Tendsto main atTop (𝓝 (Real.log b / Real.log 4)) := by
    have h := hfloor.mul_const (Real.log b / Real.log 4)
    rw [one_mul] at h
    apply h.congr
    intro X
    dsimp only [main, Real.logb]
    rw [div_div_eq_mul_div]
    field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 4)).ne']
  have herr : Tendsto (fun X : ℕ => Real.log K / Real.log X) atTop (𝓝 0) := hlog.const_div_atTop _
  have hbnds : ∀ᶠ X : ℕ in atTop, main X ≤ Real.log (digitalBasisMoment p X) / Real.log X ∧
      Real.log (digitalBasisMoment p X) / Real.log X ≤ Real.log K / Real.log X + main X := by
    filter_upwards [eventually_gt_atTop 1] with X hX
    obtain ⟨hl, hu⟩ := digitalBasisMoment_bounds p X hp (by omega)
    have hlo : (b : ℝ) ^ Nat.log 4 X ≤ digitalBasisMoment p X := by exact_mod_cast hl
    have hhi : (digitalBasisMoment p X : ℝ) ≤ K * (b : ℝ) ^ Nat.log 4 X := by exact_mod_cast hu
    have hpos := pow_pos hb (Nat.log 4 X)
    have hden := (Real.log_pos (Nat.one_lt_cast.mpr hX)).le
    dsimp only [main]
    constructor
    · apply div_le_div_of_nonneg_right _ hden
      simpa only [Real.log_pow] using Real.log_le_log hpos hlo
    · rw [← add_div]
      apply div_le_div_of_nonneg_right _ hden
      simpa only [Real.log_mul hK.ne' hpos.ne', Real.log_pow] using
        Real.log_le_log (hpos.trans_le hlo) hhi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hmain _ (hbnds.mono fun _ h => h.1)
    (hbnds.mono fun _ h => h.2)
  simpa only [zero_add] using herr.add hmain

/-- For `p ≥ 2` the factor `2 + 2^p` exceeds four, so the moment divided by
the cutoff tends to infinity along the full sequence of natural cutoffs. -/
theorem tendsto_digitalBasisMoment_div_atTop (p : ℕ) (hp : 2 ≤ p) :
    Tendsto (fun X : ℕ => (digitalBasisMoment p X : ℝ) / X) atTop atTop := by
  let b : ℕ := 2 + 2 ^ p
  have htwo : (2 : ℕ) ^ 2 ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hp
  have hb : (4 : ℝ) < b := by exact_mod_cast (show 4 < b by dsimp [b]; omega)
  have hk : Tendsto (Nat.log 4) atTop atTop :=
    tendsto_atTop_atTop.mpr fun k => ⟨4 ^ k, fun _ h => Nat.le_log_of_pow_le (by decide) h⟩
  have hgeom := (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div (by norm_num)).mpr hb)).comp hk
  refine tendsto_atTop_mono' atTop ?_ (hgeom.atTop_div_const (show (0 : ℝ) < 4 by norm_num))
  filter_upwards [eventually_gt_atTop 0] with X hX
  let k := Nat.log 4 X
  have hnum : b ^ k ≤ digitalBasisMoment p X := (digitalBasisMoment_bounds p X (by omega) hX).1
  have hden : X ≤ 4 ^ (k + 1) := (Nat.lt_pow_succ_log_self (by decide) X).le
  calc
    ((b : ℝ) / 4) ^ k / 4 = (b : ℝ) ^ k / (4 : ℝ) ^ (k + 1) := by rw [div_pow, div_div, pow_succ]
    _ ≤ _ := div_le_div₀ (by positivity) (by exact_mod_cast hnum) (by exact_mod_cast hX)
      (by exact_mod_cast hden)

end ErdosSwarm.Erdos28

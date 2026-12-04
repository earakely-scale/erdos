import ErdosSwarm.Erdos530Gap103.Data
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The analytic estimates for the 102/103 row of Erdős #530

Section 5 of `experiments/erdos530/upper-new-cover/NOTES.md` uses the fingerprint
construction of Phal and Gemini, *An Upper Bound Below sqrt(N) for Guaranteed Sidon
Subsets of N-Element Sets*, §4.

Put `m = √M` and `u = m^(1/8) ≥ 2^45`. The bound `log x ≤ x − 1` at `x = u / 2^45`
gives `log m ≤ u` and `1 + log (u/32) ≤ 29 u / 2^45`. Thus the recorded sets cost
at most `4640 m / 2^45` in the logarithm of the count. The fingerprint and refinement
terms cost at most `6 u^7` and `96 u^7`. Their sum with the recorded-set term is at
most `4742 m / 2^45`, strictly below the available exponent.
-/

namespace ErdosSwarm.Erdos530Gap103

open ErdosSwarm.Erdos530Gap

/-- The tangent bound for `log (u / 2^45)` controls both logarithmic factors. -/
private theorem log_bounds {u : ℝ} (hu : (2 : ℝ) ^ 45 ≤ u) :
    8 * Real.log u ≤ u ∧
      1 + Real.log u - Real.log 32 ≤ 29 * u / 2 ^ 45 := by
  have hu₀ : 0 < u := lt_of_lt_of_le (by norm_num) hu
  have ht := Real.log_le_sub_one_of_pos (show 0 < u / (2 : ℝ) ^ 45 by positivity)
  rw [Real.log_div hu₀.ne' (by positivity), Real.log_pow] at ht
  have h32 : Real.log 32 = 5 * Real.log 2 := by
    convert Real.log_pow (2 : ℝ) 5 using 1 <;> norm_num
  have h2 : Real.log 2 ≤ 7 / 10 := Real.log_two_lt_d9.le.trans (by norm_num)
  rw [h32]
  constructor <;> linarith only [hu, ht, h2]

/-- At this scale the fingerprint rate is at most `u⁻²`, so the two terms in
`coverLog` are at most `4 u⁷` and `2 u`, respectively. -/
private theorem coverLog_le {M : ℕ} {u : ℝ} (hu : (2 : ℝ) ^ 45 ≤ u)
    (hm : u ^ 8 = Real.sqrt M) (hlog : Real.log M ≤ 2 * u) :
    coverLog M tau ≤ 6 * u ^ 7 := by
  have hu₀ : 0 < u := lt_of_lt_of_le (by norm_num) hu
  have hrate : fingerprintRate M tau ≤ 1 / u ^ 2 := by
    apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
    have hx : 0 ≤ 3240000 * Real.log M / (tau * Real.sqrt M) := by
      unfold tau
      positivity
    calc
      fingerprintRate M tau ^ 3 = 3240000 * Real.log M / (tau * u ^ 8) := by
        unfold fingerprintRate
        rw [← Real.rpow_mul_natCast hx, hm]
        norm_num
      _ ≤ 3240000 * (2 * u) / (tau * u ^ 8) := by unfold tau; gcongr
      _ = 207360000 * (u / u ^ 8) := by
        unfold tau
        field_simp
        ring
      _ ≤ u * (u / u ^ 8) := by
        gcongr
        exact le_trans (by norm_num) hu
      _ = (1 / u ^ 2) ^ 3 := by field_simp
  calc
    coverLog M tau ≤ (2 * (1 / u ^ 2) * u ^ 8 + 1) * (2 * u) := by
      unfold coverLog
      rw [← hm]
      gcongr
    _ = 4 * u ^ 7 + 2 * u := by field_simp; ring
    _ ≤ 6 * u ^ 7 := by
      have hu₁ : 1 ≤ u := le_trans (by norm_num) hu
      have hp : u ^ 1 ≤ u ^ 7 := pow_le_pow_right₀ hu₁ (by decide)
      linarith only [hp]

/-- At `√M ≥ 2^360` the endpoint error and tail fit below the margin for the
`102/103` row, and all three entropies fit below its deletion exponent. -/
theorem entropy_and_error_103 {M : ℕ} (hm : (2 : ℝ) ^ 360 ≤ Real.sqrt M) :
    intervalError (Real.sqrt M) + tail < gap ∧
      coverLog M tau + recordLog (Real.sqrt M) + refinementLog (Real.sqrt M) <
        (tail ^ 2 - reserve) * Real.sqrt M := by
  set m := Real.sqrt (M : ℝ) with hmdef
  let u := m ^ (1 / 8 : ℝ)
  have hm₀ : 0 < m := lt_of_lt_of_le (by norm_num) hm
  have hu₀ : 0 < u := Real.rpow_pos_of_pos hm₀ _
  have hu8 : u ^ 8 = m := by
    dsimp [u]
    rw [← Real.rpow_mul_natCast hm₀.le]
    norm_num
  have hpower (a : ℝ) : m ^ a = u ^ (8 * a) := by
    rw [← hu8, ← Real.rpow_natCast_mul hu₀.le]
    norm_num
  have hlarge : (2 : ℝ) ^ 45 ≤ u := by
    apply le_of_pow_le_pow_left₀ (n := 8) (by decide) hu₀.le
    rw [hu8, ← pow_mul]
    exact hm
  constructor
  · have herror : intervalError m = 52 / u + 64 / u ^ 2 := by
      unfold intervalError
      rw [Real.rpow_neg hm₀.le, Real.rpow_neg hm₀.le, hpower (1/8), hpower (1/4)]
      norm_num [div_eq_mul_inv]
    rw [herror]
    calc 52 / u + 64 / u ^ 2 + tail
        ≤ 52 / (2 : ℝ) ^ 45 + 64 / ((2 : ℝ) ^ 45) ^ 2 + tail := by gcongr
      _ < gap := by norm_num [tail, gap]
  · obtain ⟨hlog, hrecord⟩ := log_bounds hlarge
    have hlogm : Real.log m = 8 * Real.log u := by
      rw [← hu8, Real.log_pow]
      norm_num
    have hM : m ^ 2 = (M : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    have hlogM : Real.log M ≤ 2 * u := by
      rw [← hM, Real.log_pow, hlogm]
      exact mul_le_mul_of_nonneg_left hlog (by norm_num : (0 : ℝ) ≤ 2)
    have hcover := coverLog_le hlarge (hu8.trans hmdef) hlogM
    have href : refinementLog m ≤ 96 * u ^ 7 := by
      calc refinementLog m = 96 * u ^ 6 * (8 * Real.log u) := by
             unfold refinementLog
             rw [hpower (3/4), hlogm]
             norm_num
           _ ≤ 96 * u ^ 6 * u := by gcongr
           _ = _ := by ring
    have hrec : recordLog m ≤ 4640 / 2 ^ 45 * m := by
      calc recordLog m = 160 * u ^ 7 * (1 + Real.log u - Real.log 32) := by
             unfold recordLog
             rw [hpower (7/8), hlogm]
             norm_num
           _ ≤ 160 * u ^ 7 * (29 * u / 2 ^ 45) := by gcongr
           _ = _ := by rw [← hu8]; ring
    have hscale : (2 : ℝ) ^ 45 * u ^ 7 ≤ m := by
      calc (2 : ℝ) ^ 45 * u ^ 7 ≤ u * u ^ 7 := by gcongr
           _ = m := by rw [← hu8]; ring
    calc
      coverLog M tau + recordLog m + refinementLog m ≤ 4742 / 2 ^ 45 * m := by
        linarith only [hcover, href, hrec, hscale]
      _ < (tail ^ 2 - reserve) * m := by
        exact mul_lt_mul_of_pos_right (by norm_num [tail, reserve]) hm₀

end ErdosSwarm.Erdos530Gap103

import ErdosSwarm.Erdos530Gap78.Data
import ErdosSwarm.Erdos530Gap103.Parameters
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The pair-tail estimate for the 77/78 upper bound in Erdős #530

The exponential moment in `experiments/erdos530/upper-smaller-k2/tail78_check.py`
has two graph coefficients. We enclose their logarithms and the log tilt by a
cubic Taylor estimate. The graph-size hypothesis bounds the resulting affine
function on the three ranges cut out by `λ = 4/10⁶` and `λ = 7/(96·32)`.
For the container count we use `Erdos530Gap103.entropy_and_error_103`, which
bounds the fingerprint count from Phal and Gemini, *An Upper Bound Below sqrt(N)
for Guaranteed Sidon Subsets of N-Element Sets*, §4, together with the record count.
-/

namespace ErdosSwarm.Erdos530Gap78

open ErdosSwarm.Erdos530Gap

noncomputable section

set_option exponentiation.threshold 1024

private abbrev momentA : ℝ :=
  let q := 1 - (delta : ℝ)
  1 - q + q * tilt

private abbrev momentB : ℝ :=
  let q := 1 - (delta : ℝ)
  (1 - q) ^ 2 + (1 - (1 - q) ^ 2) * tilt

/-- Third-order Taylor bounds for `log z` on `1 ≤ z < 2`. -/
private theorem log_cubic_bounds {z : ℝ} (h₁ : 1 ≤ z) (h₂ : z < 2) :
    let x := z - 1
    let t := x - x ^ 2 / 2 + x ^ 3 / 3
    let r := x ^ 4 / (1 - x)
    t - r ≤ Real.log z ∧ Real.log z ≤ t + r := by
  have habs : |1 - z| = z - 1 := abs_sub_comm 1 z ▸ abs_of_nonneg (sub_nonneg.mpr h₁)
  have h := Real.abs_log_sub_add_sum_range_le (x := 1 - z) (by rw [habs]; linarith) 3
  rw [habs, sub_sub_cancel] at h
  norm_num [Finset.sum_range_succ] at h
  obtain ⟨hl, hu⟩ := abs_le.mp h
  dsimp only
  constructor <;> linarith only [hl, hu]

/-- Round the coefficient of the negative term down and the two positive
coefficients up, with common denominator `10¹¹`. -/
private theorem moment_log_bounds :
    29995500 / 10 ^ 11 ≤ Real.log tilt ∧
      Real.log (momentA ^ 2 / momentB) ≤ 27821545 / 10 ^ 11 ∧
      Real.log (momentB / momentA) ≤ 1066533 / 10 ^ 11 := by
  have hy := log_cubic_bounds (z := tilt) (by norm_num [tilt]) (by norm_num [tilt])
  have ha := log_cubic_bounds (z := momentA ^ 2 / momentB)
    (by norm_num [momentA, momentB, tilt, delta]) (by norm_num [momentA, momentB, tilt, delta])
  have hb := log_cubic_bounds (z := momentB / momentA)
    (by norm_num [momentA, momentB, tilt, delta]) (by norm_num [momentA, momentB, tilt, delta])
  exact ⟨le_trans (by norm_num [tilt]) hy.1,
    ha.2.trans (by norm_num [momentA, momentB, tilt, delta]),
    hb.2.trans (by norm_num [momentA, momentB, tilt, delta])⟩

/-- Uniform allowances for the interval bound, fixed vertices and refined-pair count. -/
private theorem scale_bounds {m : ℝ} (hm : (2 : ℝ) ^ 360 ≤ m) :
    52 * m ^ (-(1 / 8 : ℝ)) ≤ 1 / 1000 ∧
      64 * m ^ (27 / 32 : ℝ) ≤ m / 10 ^ 9 ∧ refinedLog m ≤ m / 10 ^ 10 := by
  have hm₁ : 1 ≤ m := le_trans (by norm_num) hm
  have hm₀ : 0 < m := lt_of_lt_of_le zero_lt_one hm₁
  have hlarge : (2 : ℝ) ^ 45 ≤ m ^ (1 / 8 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 8) (by decide) (by positivity)
    rw [← pow_mul, ← Real.rpow_mul_natCast hm₀.le]
    change (2 : ℝ) ^ 360 ≤ m ^ ((1 / 8 : ℝ) * 8)
    rwa [show (1 / 8 : ℝ) * 8 = 1 by norm_num, Real.rpow_one]
  have hdecay : m ^ (-(1 / 8 : ℝ)) ≤ 1 / 2 ^ 45 := by
    rw [Real.rpow_neg hm₀.le, ← one_div]
    gcongr
  have hseven : m ^ (7 / 8 : ℝ) ≤ (1 / 2 ^ 45) * m := by
    rw [show (7 / 8 : ℝ) = -(1 / 8 : ℝ) + 1 by norm_num, Real.rpow_add hm₀, Real.rpow_one]
    exact mul_le_mul_of_nonneg_right hdecay hm₀.le
  have hpow := Real.rpow_le_rpow_of_exponent_le hm₁ (by norm_num : (27 / 32 : ℝ) ≤ 7 / 8)
  refine ⟨by linarith only [hdecay], by linarith only [hpow, hseven, hm₀], ?_⟩
  have hlog := Real.log_le_rpow_div hm₀.le (by norm_num : 0 < (1 / 32 : ℝ))
  have hfactor : 1 + 5 / 16 * Real.log m ≤ 11 * m ^ (1 / 32 : ℝ) := by
    linarith only [hlog, Real.one_le_rpow hm₁ (by norm_num : 0 ≤ (1 / 32 : ℝ))]
  calc
    refinedLog m ≤ 24 * m ^ (27 / 32 : ℝ) * (11 * m ^ (1 / 32 : ℝ)) := by
      unfold refinedLog
      gcongr
    _ = 264 * (m ^ (27 / 32 : ℝ) * m ^ (1 / 32 : ℝ)) := by ring
    _ = 264 * m ^ (7 / 8 : ℝ) := by rw [← Real.rpow_add hm₀]; norm_num
    _ ≤ m / 10 ^ 10 := by linarith only [hseven, hm₀]

/-- For `a/m ≥ 1 − 4/10⁶`, use the interval bound on `a`. For
`a/m ≤ 1 − 7/3072`, use the outer width. In between, set `λ = 1 − a/m`. -/
private theorem affine_tail {m a n : ℝ} (hm : 0 < m) (ha : a ≤ (1 + 1 / 1000) * m)
    (hn : n ≤ (1 + 7 / 32) * m)
    (hsize : ∀ lam : ℝ, 4 / 10 ^ 6 ≤ lam → lam ≤ 1 / 100 →
      (1 - lam) * m ≤ a → n < (1 + 96 * lam) * m) :
    -(31 / 32 - 1 / 10 ^ 9) * m * (29995500 / 10 ^ 11) +
      a * (27821545 / 10 ^ 11) + n * (1066533 / 10 ^ 11) ≤ -m / 10 ^ 9 := by
  by_cases htop : (1 - 4 / 10 ^ 6) * m ≤ a
  · have hw := hsize (4 / 10 ^ 6) le_rfl (by norm_num) htop
    linarith only [hm, ha, hw]
  by_cases hleft : a ≤ (1 - 7 / 3072) * m
  · linarith only [hm, hn, hleft]
  let lam := 1 - a / m
  have heq : (1 - lam) * m = a := by
    dsimp only [lam]
    rw [sub_sub_cancel, div_mul_cancel₀ _ hm.ne']
  have hlo : 4 / 10 ^ 6 ≤ lam := by
    have h := (div_le_iff₀ hm).mpr (not_le.mp htop).le
    dsimp [lam]
    linarith only [h]
  have hhi : lam ≤ 7 / 3072 := by
    have h := (le_div_iff₀ hm).mpr (not_le.mp hleft).le
    dsimp [lam]
    linarith only [h]
  have hw := hsize lam hlo (hhi.trans (by norm_num)) heq.le
  linarith only [hm, not_le.mp hleft, heq, hw]

/-- For every admissible pair at `√M ≥ 2^360`, the exponential-moment tail
times the number of containers and refined pairs is less than `1/4`. -/
theorem pair_tail_78 {M : ℕ} (hm : (2 : ℝ) ^ 360 ≤ Real.sqrt M) {α n : ℕ}
    (hα : (α : ℝ) ≤ (1 + 52 * Real.sqrt M ^ (-(1 / 8 : ℝ))) * Real.sqrt M)
    (hn : (n : ℝ) ≤ (1 + K * tau) * Real.sqrt M)
    (hsize : ∀ lam : ℝ, 4 / 10 ^ 6 ≤ lam → lam ≤ 1 / 100 →
      (1 - lam) * Real.sqrt M ≤ α → (n : ℝ) < (1 + 96 * lam) * Real.sqrt M) :
    let q := 1 - (delta : ℝ)
    let A := 1 - q + q * tilt
    let B := (1 - q) ^ 2 + (1 - (1 - q) ^ 2) * tilt
    Real.exp (coverLog M tau + Erdos530Gap103.recordLog (Real.sqrt M) +
        refinedLog (Real.sqrt M)) *
      (tilt ^ (-((seedSize M tau : ℝ) - 64 * Real.sqrt M ^ (27 / 32 : ℝ))) *
        (A ^ 2 / B) ^ α * (B / A) ^ n) < 1 / 4 := by
  set m := Real.sqrt (M : ℝ)
  change Real.exp (coverLog M tau + Erdos530Gap103.recordLog m + refinedLog m) *
    (tilt ^ (-((seedSize M tau : ℝ) - 64 * m ^ (27 / 32 : ℝ))) *
      (momentA ^ 2 / momentB) ^ α * (momentB / momentA) ^ n) < 1 / 4
  have hm₁ : 1 ≤ m := le_trans (by norm_num) hm
  have hm₀ := zero_lt_one.trans_le hm₁
  obtain ⟨herr, hfixed, hrefined⟩ := scale_bounds hm
  have ha := hα.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl herr) hm₀.le)
  have hn' : (n : ℝ) ≤ (1 + 7 / 32) * m := by
    norm_num [K, tau, Erdos530Gap103.tau] at hn ⊢
    exact hn
  have hmain := affine_tail hm₀ ha hn' hsize
  have hcounts : coverLog M tau + Erdos530Gap103.recordLog m + refinedLog m ≤
      m / (2 * 10 ^ 9) := by
    have hc := (Erdos530Gap103.entropy_and_error_103 (M := M) hm).2
    change coverLog M tau + Erdos530Gap103.recordLog m + refinementLog m <
      (Erdos530Gap103.tail ^ 2 - Erdos530Gap103.reserve) * m at hc
    have hr : 0 ≤ refinementLog m := by
      have hlog := Real.log_nonneg hm₁
      unfold refinementLog
      positivity
    norm_num [Erdos530Gap103.tail, Erdos530Gap103.reserve] at hc
    linarith only [hc, hr, hrefined, hm₀]
  have hk : (1 - tau) * m ≤ (seedSize M tau : ℝ) := Nat.le_ceil _
  rw [show 1 - tau = 31 / 32 by norm_num [tau, Erdos530Gap103.tau]] at hk
  have hseed : (31 / 32 - 1 / 10 ^ 9) * m ≤ (seedSize M tau : ℝ) - 64 * m ^ (27 / 32 : ℝ) := by
    linarith only [hk, hfixed]
  obtain ⟨hy, hA, hB⟩ := moment_log_bounds
  have hseed₀ : 0 ≤ (31 / 32 - 1 / 10 ^ 9) * m := mul_nonneg (by norm_num) hm₀.le
  have hneg := mul_le_mul hseed hy (by norm_num) (hseed₀.trans hseed)
  have hlogA := mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg α : 0 ≤ (α : ℝ))
  have hlogB := mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg n : 0 ≤ (n : ℝ))
  have hy₀ : 0 < tilt := by norm_num [tilt]
  have hA₀ : 0 < momentA ^ 2 / momentB := by norm_num [momentA, momentB, tilt, delta]
  have hB₀ : 0 < momentB / momentA := by norm_num [momentA, momentB, tilt, delta]
  apply (Real.log_lt_log_iff (by positivity) (by norm_num)).mp
  rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp,
    Real.log_mul (by positivity) (pow_pos hB₀ n).ne',
    Real.log_mul (Real.rpow_pos_of_pos hy₀ _).ne' (pow_pos hA₀ α).ne',
    Real.log_rpow hy₀, Real.log_pow, Real.log_pow,
    show Real.log (1 / 4 : ℝ) = -Real.log 4 by rw [one_div, Real.log_inv]]
  have hfour := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
  linarith only [hcounts, hmain, hneg, hlogA, hlogB, hm, hfour]

end

end ErdosSwarm.Erdos530Gap78

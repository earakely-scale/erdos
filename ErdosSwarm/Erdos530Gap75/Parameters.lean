import ErdosSwarm.Erdos530Gap75.Data
import ErdosSwarm.Erdos530Gap78.Parameters
import Batteries.Tactic.OpenPrivate

/-!
# The pair-tail estimate for the 74/75 upper bound in Erdős #530 (brief B4′)

`pair_tail_75 : PairTail75`, the statement of `Erdos530Gap75/Plan.lean`: for `√M ≥ 2^360`
the exponential-moment tail of an admissible pair `(α, n)`, times the number of containers
and refined pairs, is less than `1/4`. Here the cover has width `1 + Kτ` with `K = 2999/500`
and the deletion parameter is `δ = 0.03596` (`experiments/erdos530/upper-smaller-k3/NOTES.md`
§4, numbers in `tail75_check.py`).

The proof is that of `Erdos530Gap78.pair_tail_78` with new numerals. The logarithms of the
tilt and of the two graph coefficients are enclosed by the cubic Taylor estimate
`log_cubic_bounds` of `Erdos530Gap78/Parameters.lean`, and the graph-size hypothesis bounds
the resulting affine function on the three ranges cut out by `λ = 4/10⁶` and
`λ = Kτ/96 = 2999/1536000`. Its values at the three extreme points are below
`−1.12·10⁻⁶·m`, `−1.40·10⁻⁶·m` and `−6.71·10⁻⁹·m`; the counts cost at most `5·10⁻¹⁰·m`
(`Erdos530Gap103.entropy_and_error_103` and `scale_bounds`). The numerals are recomputed
exactly by `experiments/erdos530/upper-smaller-k3/tail75_numerals.py`.

The two private lemmas `log_cubic_bounds` and `scale_bounds` of the accepted file do not
depend on `K` or `δ`; they are used through `open private`, so that file is not changed.
-/

namespace ErdosSwarm.Erdos530Gap75

open ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap103 (tau recordLog)
open ErdosSwarm.Erdos530Gap78 (refinedLog tilt)

open private log_cubic_bounds scale_bounds from ErdosSwarm.Erdos530Gap78.Parameters

noncomputable section

set_option exponentiation.threshold 1024

private abbrev momentA : ℝ :=
  let q := 1 - (delta : ℝ)
  1 - q + q * tilt

private abbrev momentB : ℝ :=
  let q := 1 - (delta : ℝ)
  (1 - q) ^ 2 + (1 - (1 - q) ^ 2) * tilt

/-- The cubic Taylor enclosures at `δ = 0.03596`: the coefficient of the negative term is
rounded down and the two positive coefficients up, with common denominator `10¹¹`. -/
private theorem moment_log_bounds :
    29995500 / 10 ^ 11 ≤ Real.log tilt ∧
      Real.log (momentA ^ 2 / momentB) ≤ 27877319 / 10 ^ 11 ∧
      Real.log (momentB / momentA) ≤ 1039701 / 10 ^ 11 := by
  have hy := log_cubic_bounds (z := tilt) (by norm_num [tilt]) (by norm_num [tilt])
  have ha := log_cubic_bounds (z := momentA ^ 2 / momentB)
    (by norm_num [momentA, momentB, tilt, delta]) (by norm_num [momentA, momentB, tilt, delta])
  have hb := log_cubic_bounds (z := momentB / momentA)
    (by norm_num [momentA, momentB, tilt, delta]) (by norm_num [momentA, momentB, tilt, delta])
  exact ⟨le_trans (by norm_num [tilt]) hy.1,
    ha.2.trans (by norm_num [momentA, momentB, tilt, delta]),
    hb.2.trans (by norm_num [momentA, momentB, tilt, delta])⟩

/-- For `a/m ≥ 1 − 4/10⁶`, use the interval bound on `a`. For `a/m ≤ 1 − Kτ/96`, use the
outer width `1 + Kτ = 1 + 2999/16000`. In between, set `λ = 1 − a/m`. -/
private theorem affine_tail {m a n : ℝ} (hm : 0 < m) (ha : a ≤ (1 + 1 / 1000) * m)
    (hn : n ≤ (1 + 2999 / 16000) * m)
    (hsize : ∀ lam : ℝ, 4 / 10 ^ 6 ≤ lam → lam ≤ 1 / 100 →
      (1 - lam) * m ≤ a → n < (1 + 96 * lam) * m) :
    -(31 / 32 - 1 / 10 ^ 9) * m * (29995500 / 10 ^ 11) +
      a * (27877319 / 10 ^ 11) + n * (1039701 / 10 ^ 11) ≤ -m / 10 ^ 9 := by
  by_cases htop : (1 - 4 / 10 ^ 6) * m ≤ a
  · have hw := hsize (4 / 10 ^ 6) le_rfl (by norm_num) htop
    linarith only [hm, ha, hw]
  by_cases hleft : a ≤ (1 - 2999 / 1536000) * m
  · linarith only [hm, hn, hleft]
  let lam := 1 - a / m
  have heq : (1 - lam) * m = a := by
    dsimp only [lam]
    rw [sub_sub_cancel, div_mul_cancel₀ _ hm.ne']
  have hlo : 4 / 10 ^ 6 ≤ lam := by
    have h := (div_le_iff₀ hm).mpr (not_le.mp htop).le
    dsimp [lam]
    linarith only [h]
  have hhi : lam ≤ 2999 / 1536000 := by
    have h := (le_div_iff₀ hm).mpr (not_le.mp hleft).le
    dsimp [lam]
    linarith only [h]
  have hw := hsize lam hlo (hhi.trans (by norm_num)) heq.le
  linarith only [hm, not_le.mp hleft, heq, hw]

/-- **B4′.** For every admissible pair at `√M ≥ 2^360`, the exponential-moment tail times
the number of containers and refined pairs is less than `1/4`, with the cover width
`1 + Kτ`, `K = 2999/500`, and `δ = 0.03596`. -/
theorem pair_tail_75 : PairTail75 := by
  intro M hm α n hα hn hsize
  set m := Real.sqrt (M : ℝ)
  change Real.exp (coverLog M tau + recordLog m + refinedLog m) *
    (tilt ^ (-((seedSize M tau : ℝ) - 64 * m ^ (27 / 32 : ℝ))) *
      (momentA ^ 2 / momentB) ^ α * (momentB / momentA) ^ n) < 1 / 4
  have hm₁ : 1 ≤ m := le_trans (by norm_num) hm
  have hm₀ := zero_lt_one.trans_le hm₁
  obtain ⟨herr, hfixed, hrefined⟩ := scale_bounds hm
  have ha := hα.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl herr) hm₀.le)
  have hn' : (n : ℝ) ≤ (1 + 2999 / 16000) * m := by
    norm_num [K, tau] at hn ⊢
    exact hn
  have hmain := affine_tail hm₀ ha hn' hsize
  have hcounts : coverLog M tau + recordLog m + refinedLog m ≤ m / (2 * 10 ^ 9) := by
    have hc := (Erdos530Gap103.entropy_and_error_103 (M := M) hm).2
    change coverLog M tau + recordLog m + refinementLog m <
      (Erdos530Gap103.tail ^ 2 - Erdos530Gap103.reserve) * m at hc
    have hr : 0 ≤ refinementLog m := by
      have hlog := Real.log_nonneg hm₁
      unfold refinementLog
      positivity
    norm_num [Erdos530Gap103.tail, Erdos530Gap103.reserve] at hc
    linarith only [hc, hr, hrefined, hm₀]
  have hk : (1 - tau) * m ≤ (seedSize M tau : ℝ) := Nat.le_ceil _
  rw [show 1 - tau = 31 / 32 by norm_num [tau]] at hk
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

end ErdosSwarm.Erdos530Gap75

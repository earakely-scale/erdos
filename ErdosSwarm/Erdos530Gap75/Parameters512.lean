import ErdosSwarm.Erdos530Gap75.Parameters

/-!
# The pair-tail estimate at `m ≥ 2^256` for the 74/75 bound in Erdős #530 (brief C7)

`pair_tail_75_512 : PairTail75At512`, the statement of `Erdos530Gap75/Plan.lean`: for
`√M ≥ 2^256` the exponential-moment tail of an admissible pair `(α, n)`, times
`exp (outerRate·m)` (the count allowed for the outer cover, `outerRate =
1.4012·10⁻⁹`) and the number of refined pairs, is less than `1/4`. The cover width is
`1 + Kτ`, `K = 2999/500`, and `δ = 0.03596`, as in `pair_tail_75`
(`experiments/erdos530/upper-smaller-k3/NOTES.md` §4; numbers in `tail75_check.py`, second
table).

This is a statement about real numbers only. It is one input of the bound at
`N ≥ 2^512`; the other one, the cover `Cover75At512`, is proved in `FixedCover.lean` by one
refinement at a fixed level, and `Main512.lean` exports `visible_gap_75`.

The proof is that of `pair_tail_75` with two changes.

* The affine function of `(α, n)` is bounded by its value at the worst extreme point,
  `−6.7137·10⁻⁹·m`, instead of the `−10⁻⁹·m` that sufficed at `2^360` (`affine_tail_sharp`).
* At `m = 2^256` the refined count is not negligible: `refinedLog m ≈ 1.2324·10⁻⁹·m`. With
  `y = m^(1/32) ≥ 2^8` it is `24·y^27·(1 + 10·log y)`, and the tangent of the logarithm at
  `2^8` gives `1 + 10·log y ≤ (57/256)·y`, hence `refinedLog m ≤ (24·57/2^40)·m <
  1.25·10⁻⁹·m` (`scale_bounds_256`).

So the logarithm of the product is at most `(−6.7 + 1.4012 + 1.25)·10⁻⁹·m < −4·10⁻⁹·m`.

The enclosures `moment_log_bounds` of the three logarithms do not depend on the threshold;
they are private in `Parameters.lean` and are used through `open private`, so that file is
not changed.
-/

namespace ErdosSwarm.Erdos530Gap75

open ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap103 (tau)
open ErdosSwarm.Erdos530Gap78 (refinedLog tilt)

open private momentA momentB moment_log_bounds from ErdosSwarm.Erdos530Gap75.Parameters

noncomputable section

set_option exponentiation.threshold 1024

/-- Uniform allowances at `m ≥ 2^256` for the interval bound, the fixed vertices and the
refined-pair count. The last one is within one percent of the truth at `m = 2^256`. -/
private theorem scale_bounds_256 {m : ℝ} (hm : (2 : ℝ) ^ 256 ≤ m) :
    52 * m ^ (-(1 / 8 : ℝ)) ≤ 1 / 1000 ∧
      64 * m ^ (27 / 32 : ℝ) ≤ m / 10 ^ 9 ∧ refinedLog m ≤ 125 / 10 ^ 11 * m := by
  have hm₁ : 1 ≤ m := le_trans (by norm_num) hm
  have hm₀ : 0 < m := lt_of_lt_of_le zero_lt_one hm₁
  set y : ℝ := m ^ (1 / 32 : ℝ) with hy
  have hy₀ : 0 < y := Real.rpow_pos_of_pos hm₀ _
  have hy32 : y ^ 32 = m := by
    rw [hy, ← Real.rpow_mul_natCast hm₀.le]
    norm_num
  have hy256 : (256 : ℝ) ≤ y := by
    apply le_of_pow_le_pow_left₀ (n := 32) (by decide) hy₀.le
    rw [hy32]
    exact le_trans (by norm_num) hm
  have hy27 : m ^ (27 / 32 : ℝ) = y ^ 27 := by
    rw [hy, ← Real.rpow_mul_natCast hm₀.le]
    norm_num
  have hy4 : m ^ (-(1 / 8 : ℝ)) = (y ^ 4)⁻¹ := by
    rw [hy, ← Real.rpow_mul_natCast hm₀.le, ← Real.rpow_neg hm₀.le]
    norm_num
  have hlogm : Real.log m = 32 * Real.log y := by
    rw [hy, Real.log_rpow hm₀]
    ring
  have hp4 : (256 : ℝ) ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ (by norm_num) hy256 4
  have hp5 : (256 : ℝ) ^ 5 ≤ y ^ 5 := pow_le_pow_left₀ (by norm_num) hy256 5
  have hy27₀ : 0 < y ^ 27 := pow_pos hy₀ 27
  have hy28₀ : 0 < y ^ 28 := pow_pos hy₀ 28
  refine ⟨?_, ?_, ?_⟩
  · rw [hy4, ← one_div]
    have h : 1 / y ^ 4 ≤ 1 / (256 : ℝ) ^ 4 := one_div_le_one_div_of_le (by norm_num) hp4
    have h256 : 1 / (256 : ℝ) ^ 4 ≤ 1 / 52000 := by norm_num
    linarith only [h, h256]
  · rw [hy27, ← hy32, show y ^ 32 = y ^ 27 * y ^ 5 by ring]
    have h := mul_le_mul_of_nonneg_left hp5 hy27₀.le
    have h64 : (64 : ℝ) * 10 ^ 9 ≤ 256 ^ 5 := by norm_num
    have h' := mul_le_mul_of_nonneg_left h64 hy27₀.le
    linarith only [h, h']
  · -- `log y ≤ log 256 + y / 256 − 1` and `log 256 = 8·log 2 < 5.5452`.
    have htan : Real.log (y / 256) ≤ y / 256 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div hy₀.ne' (by norm_num)] at htan
    have h256 : Real.log (256 : ℝ) = 8 * Real.log 2 := by
      rw [show (256 : ℝ) = 2 ^ (8 : ℕ) by norm_num, Real.log_pow]
      norm_num
    have hlog2 := Real.log_two_lt_d9
    have hfactor : 1 + 5 / 16 * Real.log m ≤ 57 / 256 * y := by
      rw [hlogm]
      linarith only [htan, h256, hlog2, hy256]
    calc
      refinedLog m ≤ 24 * y ^ 27 * (57 / 256 * y) := by
        unfold refinedLog
        rw [hy27]
        gcongr
      _ = 24 * 57 / 256 * y ^ 28 := by ring
      _ ≤ 24 * 57 / 256 * (y ^ 28 * (y ^ 4 / 256 ^ 4)) := by
        have h1 : (1 : ℝ) ≤ y ^ 4 / 256 ^ 4 := by
          rw [le_div_iff₀ (by norm_num)]
          linarith only [hp4]
        have := mul_le_mul_of_nonneg_left h1 hy28₀.le
        linarith only [this]
      _ = 24 * 57 / 256 / 256 ^ 4 * y ^ 32 := by ring
      _ ≤ 125 / 10 ^ 11 * m := by
        rw [hy32]
        have : (24 * 57 / 256 / 256 ^ 4 : ℝ) ≤ 125 / 10 ^ 11 := by norm_num
        exact mul_le_mul_of_nonneg_right this hm₀.le

/-- `affine_tail` of `Parameters.lean` with the value at the worst extreme point,
`(a, n) = ((1 − Kτ/96)m, (1 + Kτ)m)`, which is `−6.7137·10⁻⁹·m`; the other extreme point
has `−1.128·10⁻⁶·m`. -/
private theorem affine_tail_sharp {m a n : ℝ} (hm : 0 < m) (ha : a ≤ (1 + 1 / 1000) * m)
    (hn : n ≤ (1 + 2999 / 16000) * m)
    (hsize : ∀ lam : ℝ, 4 / 10 ^ 6 ≤ lam → lam ≤ 1 / 100 →
      (1 - lam) * m ≤ a → n < (1 + 96 * lam) * m) :
    -(31 / 32 - 1 / 10 ^ 9) * m * (29995500 / 10 ^ 11) +
      a * (27877319 / 10 ^ 11) + n * (1039701 / 10 ^ 11) ≤ -(67 / 10 ^ 10) * m := by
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

/-- **C7.** For every admissible pair at `√M ≥ 2^256`, the exponential-moment tail times
`exp (outerRate·√M)` and the number of refined pairs is less than `1/4`, with the cover
width `1 + Kτ`, `K = 2999/500`, and `δ = 0.03596`. -/
theorem pair_tail_75_512 : PairTail75At512 := by
  intro M hm α n hα hn hsize
  set m := Real.sqrt (M : ℝ)
  change Real.exp (outerRate * m + refinedLog m) *
    (tilt ^ (-((seedSize M tau : ℝ) - 64 * m ^ (27 / 32 : ℝ))) *
      (momentA ^ 2 / momentB) ^ α * (momentB / momentA) ^ n) < 1 / 4
  have hm₁ : 1 ≤ m := le_trans (by norm_num) hm
  have hm₀ := zero_lt_one.trans_le hm₁
  obtain ⟨herr, hfixed, hrefined⟩ := scale_bounds_256 hm
  have ha := hα.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl herr) hm₀.le)
  have hn' : (n : ℝ) ≤ (1 + 2999 / 16000) * m := by
    norm_num [K, tau] at hn ⊢
    exact hn
  have hmain := affine_tail_sharp hm₀ ha hn' hsize
  have hcounts : outerRate * m + refinedLog m ≤ 26512 / 10 ^ 13 * m := by
    norm_num [outerRate]
    linarith only [hrefined]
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
  have hbig : (10 : ℝ) ^ 10 ≤ m := le_trans (by norm_num) hm
  linarith only [hcounts, hmain, hneg, hlogA, hlogB, hbig, hfour]

end

end ErdosSwarm.Erdos530Gap75

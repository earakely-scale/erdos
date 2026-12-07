import ErdosSwarm.Erdos530Gap96.Data
import ErdosSwarm.Erdos530Gap78.Parameters
import Batteries.Tactic.OpenPrivate

/-!
# The pair-tail estimate for the 24/25 upper bound in Erdős #530 (brief T1)

`pair_tail_96 : PairTail96`, the statement of `Erdos530Gap96/Plan.lean`: for `√M ≥ 2^512`
the tilted tail of an admissible pair `(α, n)` of one leaf, times the number of containers of
the `2/25` row and of leaves, is less than `1/4`. Here the deficit is `σ = 2/25`, the record
fraction `f = 18·401/2^46`, the deletion probability `δ = 163/2000` and the tilt `y = 101/100`
(`experiments/erdos530/upper-deletion-sharper/NOTES.md` §5; numbers in
`experiments/erdos530/plan-96/tail96_check.py`, float probe `tilt_probe.py`).

The proof is that of `Erdos530Gap75.pair_tail_75_512` with new numerals.

* The logarithms of the tilt and of the two graph coefficients are enclosed by the cubic
  Taylor estimate `log_cubic_bounds` of `Erdos530Gap78/Parameters.lean` (private there, used
  through `open private`, so that file is not changed).
* With `u = m^(1/8) ≥ 2^64`, the accepted interval bound `α ≤ (1 + 52/u)m` gives
  `α ≤ (1 + 10⁻⁶)m`, and the lower bound `α ≥ seed − f·m ≥ (1 − σ − f)m` comes from the
  statement. The graph-size hypothesis with `λ = 1/1000` (top piece) or `λ = 1 − f − α/m`
  (middle piece) bounds the exponent by an affine function of `α` whose values at the
  extreme points `α/m = 1 − σ − f` and `α/m = 1 + 10⁻⁶` are `−1.1736·10⁻⁶·m` and
  `−1.9388·10⁻⁶·m` (`affine_tail96`).
* The counts: `refineRate ≤ 3.4·10⁻⁹` (from `log 2 < 0.6931471808`) and
  `coverLog M σ ≤ 48·u⁷ ≤ m/10¹⁷` (`coverLog_le96`, as `coverLog_le` of
  `Erdos530Gap103/Parameters.lean`). The bound `48/u` on the normalized cover count decreases
  in `m`, so one inequality covers every `m ≥ 2^512`.

So the logarithm of the product is at most `−1.1666·10⁻⁶·m < −log 4`. Lean-checked.
-/

namespace ErdosSwarm.Erdos530Gap96

open ErdosSwarm.Erdos530Gap

open private log_cubic_bounds from ErdosSwarm.Erdos530Gap78.Parameters

noncomputable section

set_option exponentiation.threshold 1024

private abbrev momentA : ℝ :=
  let q := 1 - (delta : ℝ)
  1 - q + q * tilt

private abbrev momentB : ℝ :=
  let q := 1 - (delta : ℝ)
  (1 - q) ^ 2 + (1 - (1 - q) ^ 2) * tilt

/-- The cubic Taylor enclosures at `δ = 163/2000` and `y = 101/100`: the coefficient of the
negative term is rounded down and the two positive coefficients up, with common denominator
`10¹¹` (`tail96_check.py`). -/
private theorem moment_log_bounds96 :
    995032323 / 10 ^ 11 ≤ Real.log tilt ∧
      Real.log (momentA ^ 2 / momentB) ≤ 840159137 / 10 ^ 11 ∧
      Real.log (momentB / momentA) ≤ 74148943 / 10 ^ 11 := by
  have hy := log_cubic_bounds (z := tilt) (by norm_num [tilt]) (by norm_num [tilt])
  have ha := log_cubic_bounds (z := momentA ^ 2 / momentB)
    (by norm_num [momentA, momentB, tilt, delta]) (by norm_num [momentA, momentB, tilt, delta])
  have hb := log_cubic_bounds (z := momentB / momentA)
    (by norm_num [momentA, momentB, tilt, delta]) (by norm_num [momentA, momentB, tilt, delta])
  exact ⟨le_trans (by norm_num [tilt]) hy.1,
    ha.2.trans (by norm_num [momentA, momentB, tilt, delta]),
    hb.2.trans (by norm_num [momentA, momentB, tilt, delta])⟩

/-- For `a/m ≥ 1 − 1/1000 − f`, use `λ = 1/1000` and the interval bound on `a`. Below, set
`λ = 1 − f − a/m ∈ [1/1000, σ]`; the bound then decreases in `a`, so its worst case is the
lower end `a = (1 − σ − f)m`. Here `f = 3609/2^45` and `σ = 2/25`. -/
private theorem affine_tail96 {m a n : ℝ} (hm : 0 < m)
    (ha0 : (1 - 2 / 25 - 3609 / 2 ^ 45) * m ≤ a) (ha : a ≤ (1 + 1 / 10 ^ 6) * m)
    (hsize : ∀ lam : ℝ, 1 / 1000 ≤ lam → lam ≤ 2 / 25 →
      (1 - lam - 3609 / 2 ^ 45) * m ≤ a → n < a + 25 / 2 * lam * m) :
    -(1 - 2 / 25 - 3609 / 2 ^ 45) * m * (995032323 / 10 ^ 11) +
      a * (840159137 / 10 ^ 11) + n * (74148943 / 10 ^ 11) ≤ -(117 / 10 ^ 8) * m := by
  by_cases htop : (1 - 1 / 1000 - 3609 / 2 ^ 45) * m ≤ a
  · have hw := hsize (1 / 1000) le_rfl (by norm_num) htop
    linarith only [hm, ha, hw]
  let lam := 1 - 3609 / 2 ^ 45 - a / m
  have heq : (1 - lam - 3609 / 2 ^ 45) * m = a := by
    dsimp only [lam]
    rw [show (1 : ℝ) - (1 - 3609 / 2 ^ 45 - a / m) - 3609 / 2 ^ 45 = a / m by ring,
      div_mul_cancel₀ _ hm.ne']
  have hlo : 1 / 1000 ≤ lam := by
    have h := (div_le_iff₀ hm).mpr (not_le.mp htop).le
    dsimp [lam]
    linarith only [h]
  have hhi : lam ≤ 2 / 25 := by
    have h := (le_div_iff₀ hm).mpr ha0
    dsimp [lam]
    linarith only [h]
  have hw := hsize lam hlo hhi heq.le
  linarith only [hm, ha0, heq, hw]

/-- The cover count of the `2/25` row at `u = m^(1/8) ≥ 2^64`: the fingerprint rate is at
most `u⁻²`, so `coverLog M σ ≤ (2u⁶ + 1)·16u ≤ 48u⁷`. -/
private theorem coverLog_le96 {M : ℕ} {u : ℝ} (hu : (2 : ℝ) ^ 64 ≤ u)
    (hm : u ^ 8 = Real.sqrt M) (hlog : Real.log M ≤ 16 * u) :
    coverLog M sigma ≤ 48 * u ^ 7 := by
  have hu₀ : 0 < u := lt_of_lt_of_le (by norm_num) hu
  have hrate : fingerprintRate M sigma ≤ 1 / u ^ 2 := by
    apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
    have hx : 0 ≤ 3240000 * Real.log M / (sigma * Real.sqrt M) := by
      have hl : 0 ≤ Real.log M := Real.log_natCast_nonneg M
      unfold sigma
      positivity
    calc
      fingerprintRate M sigma ^ 3 = 3240000 * Real.log M / (sigma * u ^ 8) := by
        unfold fingerprintRate
        rw [← Real.rpow_mul_natCast hx, hm]
        norm_num
      _ ≤ 3240000 * (16 * u) / (sigma * u ^ 8) := by unfold sigma; gcongr
      _ = 648000000 * (u / u ^ 8) := by
        unfold sigma
        field_simp
        ring
      _ ≤ u * (u / u ^ 8) := by
        gcongr
        exact le_trans (by norm_num) hu
      _ = (1 / u ^ 2) ^ 3 := by field_simp
  calc
    coverLog M sigma ≤ (2 * (1 / u ^ 2) * u ^ 8 + 1) * (16 * u) := by
      have hl : 0 ≤ Real.log M := Real.log_natCast_nonneg M
      unfold coverLog
      rw [← hm]
      gcongr
    _ = 32 * u ^ 7 + 16 * u := by field_simp; ring
    _ ≤ 48 * u ^ 7 := by
      have hu₁ : 1 ≤ u := le_trans (by norm_num) hu
      have hp : u ^ 1 ≤ u ^ 7 := pow_le_pow_right₀ hu₁ (by decide)
      linarith only [hp]

/-- Uniform allowances at `m ≥ 2^512`: the interval error, the cover count and the leaf
count. -/
private theorem scale_bounds96 {M : ℕ} (hm : (2 : ℝ) ^ 512 ≤ Real.sqrt M) :
    52 * Real.sqrt M ^ (-(1 / 8 : ℝ)) ≤ 1 / 10 ^ 6 ∧
      coverLog M sigma ≤ Real.sqrt M / 10 ^ 17 ∧ refineRate ≤ 34 / 10 ^ 10 := by
  set m := Real.sqrt (M : ℝ) with hmdef
  let u := m ^ (1 / 8 : ℝ)
  have hm₀ : 0 < m := lt_of_lt_of_le (by norm_num) hm
  have hu₀ : 0 < u := Real.rpow_pos_of_pos hm₀ _
  have hu8 : u ^ 8 = m := by
    dsimp [u]
    rw [← Real.rpow_mul_natCast hm₀.le]
    norm_num
  have hlarge : (2 : ℝ) ^ 64 ≤ u := by
    apply le_of_pow_le_pow_left₀ (n := 8) (by decide) hu₀.le
    rw [hu8, ← pow_mul]
    exact hm
  refine ⟨?_, ?_, ?_⟩
  · have hinv : m ^ (-(1 / 8 : ℝ)) = 1 / u := by
      rw [Real.rpow_neg hm₀.le]
      exact (one_div u).symm
    rw [hinv]
    have h : 1 / u ≤ 1 / (2 : ℝ) ^ 64 := one_div_le_one_div_of_le (by norm_num) hlarge
    have h' : (52 : ℝ) / 2 ^ 64 ≤ 1 / 10 ^ 6 := by norm_num
    linarith only [h, h']
  · have hlogu : Real.log u ≤ u := (Real.log_le_sub_one_of_pos hu₀).trans (by linarith)
    have hlogm : Real.log m = 8 * Real.log u := by
      rw [← hu8, Real.log_pow]
      norm_num
    have hM : m ^ 2 = (M : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    have hlogM : Real.log M ≤ 16 * u := by
      rw [← hM, Real.log_pow, hlogm]
      push_cast
      linarith only [hlogu]
    have hcover := coverLog_le96 hlarge (hu8.trans hmdef) hlogM
    have hscale : (2 : ℝ) ^ 64 * u ^ 7 ≤ m := by
      calc (2 : ℝ) ^ 64 * u ^ 7 ≤ u * u ^ 7 := by gcongr
           _ = m := by rw [← hu8]; ring
    have hu7 : 0 ≤ u ^ 7 := by positivity
    have h48 : (48 : ℝ) ≤ 2 ^ 64 / 10 ^ 17 := by norm_num
    nlinarith only [hcover, hscale, hu7, h48]
  · have hlog : Real.log (18 / 2 ^ 46 : ℝ) = Real.log 18 - 46 * Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow]
      norm_num
    have h18 : 0 ≤ Real.log (18 : ℝ) := Real.log_nonneg (by norm_num)
    have h2 := Real.log_two_lt_d9
    unfold refineRate width
    rw [hlog]
    nlinarith only [h18, h2]

/-- **T1.** For every admissible pair at `√M ≥ 2^512`, the tilted tail times the number of
containers of the `2/25` row and of leaves is less than `1/4`, with `δ = 163/2000` and tilt
`101/100`. -/
theorem pair_tail_96 : PairTail96 := by
  intro M hm α n hα0 hα hsize
  obtain ⟨herr, hcover, hrefine⟩ := scale_bounds96 hm
  set m := Real.sqrt (M : ℝ)
  change Real.exp (coverLog M sigma + refineRate * m) *
    (tilt ^ (-((seedSize M sigma : ℝ) - recFrac * m)) *
      (momentA ^ 2 / momentB) ^ α * (momentB / momentA) ^ n) < 1 / 4
  have hm₁ : 1 ≤ m := le_trans (by norm_num) hm
  have hm₀ := zero_lt_one.trans_le hm₁
  have hf : recFrac = 3609 / 2 ^ 45 := by norm_num [recFrac, width]
  have hs : sigma = 2 / 25 := rfl
  have hk : (1 - 2 / 25) * m ≤ (seedSize M sigma : ℝ) := Nat.le_ceil ((1 - sigma) * m)
  have ha := hα.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl herr) hm₀.le)
  have ha0 : (1 - 2 / 25 - 3609 / 2 ^ 45) * m ≤ (α : ℝ) := by
    rw [hf] at hα0
    linarith only [hα0, hk]
  have hsize' : ∀ lam : ℝ, 1 / 1000 ≤ lam → lam ≤ 2 / 25 →
      (1 - lam - 3609 / 2 ^ 45) * m ≤ α → (n : ℝ) < α + 25 / 2 * lam * m := by
    intro lam h1 h2 h3
    rw [← hs, ← hf] at *
    exact hsize lam h1 h2 h3
  have hmain := affine_tail96 hm₀ ha0 ha hsize'
  have hseed : (1 - 2 / 25 - 3609 / 2 ^ 45) * m ≤ (seedSize M sigma : ℝ) - recFrac * m := by
    rw [hf]
    linarith only [hk]
  obtain ⟨hy, hA, hB⟩ := moment_log_bounds96
  have hseed₀ : 0 ≤ (1 - 2 / 25 - 3609 / 2 ^ 45) * m := mul_nonneg (by norm_num) hm₀.le
  have hneg := mul_le_mul hseed hy (by norm_num) (hseed₀.trans hseed)
  have hlogA := mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg α : 0 ≤ (α : ℝ))
  have hlogB := mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg n : 0 ≤ (n : ℝ))
  have hrefm := mul_le_mul_of_nonneg_right hrefine hm₀.le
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
  linarith only [hcover, hrefm, hmain, hneg, hlogA, hlogB, hbig, hfour]

end

end ErdosSwarm.Erdos530Gap96

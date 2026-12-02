import Mathlib.Analysis.SpecialFunctions.Stirling
import ErdosSwarm.Erdos30Chebyshev

/-!
# Erdős Problem 30: Stirling's limit for Chebyshev's factorial ratio

Chebyshev's ratio `(30n)! n! / ((15n)! (10n)! (6n)!)` has logarithm
`log (30n)! + log n! - log (15n)! - log (10n)! - log (6n)!`. Normalised by `n`, this tends to
`30 log 30 - 15 log 15 - 10 log 10 - 6 log 6 = 14 log 2 + 9 log 3 + 5 log 5 > 0`.

Proof. Write `log m! = m log m - m + E m`. Stirling's formula
(`Stirling.tendsto_stirlingSeq_sqrt_pi`) gives `E m = log (stirlingSeq m) + (1/2) log (2m)`,
so `E m / m → 0`. Along `m = a n` the principal parts are `a n log n + a n log a - a n`; the
weights `30 + 1 - 15 - 10 - 6 = 0` cancel the `n log n` and `n` terms, leaving `∑ ± a log a`.

The headline result is `tendsto_chebyshevLogRatio_div`. It is stated with the shared definition
`ErdosSwarm.Erdos30.chebyshevLogRatio` from `ErdosSwarm.Erdos30Chebyshev`, and
`chebyshev_const_pos` proves the limit constant positive. The normalisation divides by `n`, not by
`30n`. Dividing by `30n` instead gives the limit `(14 log 2 + 9 log 3 + 5 log 5)/30 ≈ 0.9212`,
which is Chebyshev's lower constant for `ψ(x)/x`.

Status: Lean-checked and unconditional. This is analytic input for the prime-power intervals used in
the #30 lower-bound argument; the passage to short intervals is a later step.
-/

namespace ErdosSwarm.Erdos30

open Filter Topology

/-- The error in `log m! ≈ m log m - m`. -/
noncomputable def stirlingErr (m : ℕ) : ℝ :=
  Real.log (m.factorial : ℝ) - ((m : ℝ) * Real.log m - m)

theorem stirlingErr_eq (m : ℕ) (hm : m ≠ 0) :
    stirlingErr m = Real.log (Stirling.stirlingSeq m) + 1 / 2 * Real.log (2 * m) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  rw [Stirling.log_stirlingSeq_formula, stirlingErr,
    Real.log_div hm'.ne' (Real.exp_pos 1).ne', Real.log_exp]
  ring

/-- `log m! = m log m - m + o(m)`. -/
theorem tendsto_stirlingErr_div :
    Tendsto (fun m : ℕ => stirlingErr m / m) atTop (𝓝 0) := by
  have h1 : Tendsto (fun m : ℕ => Real.log (Stirling.stirlingSeq m)) atTop
      (𝓝 (Real.log (Real.sqrt Real.pi))) :=
    (Real.continuousAt_log (by positivity)).tendsto.comp Stirling.tendsto_stirlingSeq_sqrt_pi
  have h2 : Tendsto (fun m : ℕ => Real.log (Stirling.stirlingSeq m) / m) atTop (𝓝 0) :=
    h1.div_atTop tendsto_natCast_atTop_atTop
  have h3 : Tendsto (fun m : ℕ => Real.log (2 * m) / m) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop (1 / 2) 0 1 (by norm_num)).comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num : (0 : ℝ) < 2))
    refine h.congr fun m => ?_
    simp only [Function.comp_apply, pow_one]
    congr 1
    ring
  have h4 := h2.add (h3.const_mul (1 / 2))
  rw [mul_zero, add_zero] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with m hm
  rw [stirlingErr_eq m hm]
  ring

theorem tendsto_stirlingErr_mul_div (a : ℕ) (ha : 0 < a) :
    Tendsto (fun n : ℕ => stirlingErr (a * n) / ((a * n : ℕ) : ℝ)) atTop (𝓝 0) :=
  tendsto_stirlingErr_div.comp
    (tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n ha) tendsto_id)

/-- The log of `(a n)!` split into its principal part and the Stirling error. -/
theorem log_factorial_mul_div (a n : ℕ) (ha : 0 < a) (hn : n ≠ 0) :
    Real.log ((a * n).factorial : ℝ) / n
      = a * Real.log a + a * Real.log n - a
        + a * (stirlingErr (a * n) / ((a * n : ℕ) : ℝ)) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hdef : Real.log ((a * n).factorial : ℝ)
      = ((a * n : ℕ) : ℝ) * Real.log ((a * n : ℕ) : ℝ) - ((a * n : ℕ) : ℝ)
        + stirlingErr (a * n) := by
    rw [stirlingErr]; ring
  rw [hdef]
  push_cast
  rw [Real.log_mul ha'.ne' hn'.ne']
  field_simp

/-- For a balanced integer row on the divisors of `D`, the normalized sum of log factorials
converges to the sum of the terms `c d * (D/d) * log (D/d)`. -/
theorem tendsto_balanced_log_factorial_sum_div {D : ℕ} (hD : 0 < D) (c : ℕ → ℤ)
    (hb : ∑ d ∈ D.divisors, c d * (↑(D / d) : ℤ) = 0) :
    Tendsto (fun n : ℕ =>
      (∑ d ∈ D.divisors, (c d : ℝ) * Real.log (((D / d) * n).factorial : ℝ)) / n)
      atTop (𝓝 (∑ d ∈ D.divisors, (c d : ℝ) * (D / d : ℕ) * Real.log (D / d : ℕ))) := by
  let t (d : ℕ) := D / d
  have hbalance : ∑ d ∈ D.divisors, (c d : ℝ) * (t d : ℝ) = 0 := by
    simpa only [t, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_zero] using
      congrArg (fun z : ℤ => (z : ℝ)) hb
  have hterm (d : ℕ) (hd : d ∈ D.divisors) :
      Tendsto (fun n : ℕ => (c d : ℝ) * Real.log ((t d * n).factorial : ℝ) / n -
        ((c d : ℝ) * t d) * (Real.log n - 1))
        atTop (𝓝 ((c d : ℝ) * t d * Real.log (t d))) := by
    have ht : 0 < t d := Nat.div_pos (Nat.le_of_dvd hD (Nat.mem_divisors.mp hd).1)
      (Nat.pos_of_mem_divisors hd)
    have h := ((tendsto_stirlingErr_mul_div (t d) ht).const_mul ((c d : ℝ) * t d)).const_add
      ((c d : ℝ) * t d * Real.log (t d))
    simp only [mul_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    rw [mul_div_assoc, log_factorial_mul_div _ _ ht hn]
    ring
  refine (tendsto_finsetSum D.divisors hterm).congr fun n => ?_
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hbalance, zero_mul, sub_zero, Finset.sum_div]

/-- The limit constant `30 log 30 - 15 log 15 - 10 log 10 - 6 log 6`. -/
theorem chebyshev_const_pos :
    0 < 14 * Real.log 2 + 9 * Real.log 3 + 5 * Real.log 5 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  positivity

/-- Stirling's limit for Chebyshev's factorial ratio, normalised by `n`. -/
theorem tendsto_chebyshevLogRatio_explicit_div :
    Tendsto (fun n : ℕ =>
      (Real.log ((30 * n).factorial : ℝ) + Real.log (n.factorial : ℝ)
        - Real.log ((15 * n).factorial : ℝ) - Real.log ((10 * n).factorial : ℝ)
        - Real.log ((6 * n).factorial : ℝ)) / (n : ℝ))
      atTop (𝓝 (14 * Real.log 2 + 9 * Real.log 3 + 5 * Real.log 5)) := by
  have e30 := tendsto_stirlingErr_mul_div 30 (by norm_num)
  have e1 := tendsto_stirlingErr_mul_div 1 (by norm_num)
  have e15 := tendsto_stirlingErr_mul_div 15 (by norm_num)
  have e10 := tendsto_stirlingErr_mul_div 10 (by norm_num)
  have e6 := tendsto_stirlingErr_mul_div 6 (by norm_num)
  have hlim := ((((e30.const_mul 30).add (e1.const_mul 1)).sub (e15.const_mul 15)).sub
    (e10.const_mul 10)).sub (e6.const_mul 6)
  have hK : 14 * Real.log 2 + 9 * Real.log 3 + 5 * Real.log 5
      = 30 * Real.log 30 + 1 * Real.log 1 - 15 * Real.log 15 - 10 * Real.log 10
        - 6 * Real.log 6 := by
    have l30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
      rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    have l15 : Real.log 15 = Real.log 3 + Real.log 5 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have l10 : Real.log 10 = Real.log 2 + Real.log 5 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have l6 : Real.log 6 = Real.log 2 + Real.log 3 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    rw [l30, l15, l10, l6, Real.log_one]
    ring
  have hlim' := hlim.const_add (30 * Real.log 30 + 1 * Real.log 1 - 15 * Real.log 15
    - 10 * Real.log 10 - 6 * Real.log 6)
  simp only [mul_zero, sub_zero, add_zero] at hlim'
  rw [hK]
  refine hlim'.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  symm
  rw [show (n.factorial : ℝ) = ((1 * n).factorial : ℝ) by rw [one_mul]]
  rw [sub_div, sub_div, sub_div, add_div,
    log_factorial_mul_div 30 n (by norm_num) hn,
    log_factorial_mul_div 1 n (by norm_num) hn,
    log_factorial_mul_div 15 n (by norm_num) hn,
    log_factorial_mul_div 10 n (by norm_num) hn,
    log_factorial_mul_div 6 n (by norm_num) hn]
  push_cast
  ring

/-- **Stirling's limit for the shared Chebyshev ratio.** `chebyshevLogRatio n / n` tends to
`14 log 2 + 9 log 3 + 5 log 5`, which is positive (`chebyshev_const_pos`). The normalisation is
by `n`, and `chebyshevLogRatio n` is the logarithm of `(30n)! n! / ((15n)! (10n)! (6n)!)`. -/
theorem tendsto_chebyshevLogRatio_div :
    Tendsto (fun n : ℕ => chebyshevLogRatio n / (n : ℝ)) atTop
      (𝓝 (14 * Real.log 2 + 9 * Real.log 3 + 5 * Real.log 5)) :=
  tendsto_chebyshevLogRatio_explicit_div

end ErdosSwarm.Erdos30

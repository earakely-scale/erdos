import ErdosSwarm.Erdos30Stirling
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Chebyshev's function at arbitrarily large integer arguments

The logarithm of `N!` is the sum of `ψ(⌊N/k⌋)` over `1 ≤ k ≤ N`. Stirling's formula gives
this sum leading term `N log N`. Summing the integer quotients themselves gives the same leading
term by comparison with the harmonic sum. Thus an eventual upper or lower bound of slope `c`
on `ψ` forces the corresponding inequality between `1` and `c`. The lower witnesses are an
input to estimates for the mean normalized prime gap in Erdős problem 5.
-/

open Filter Finset ArithmeticFunction
open scoped Topology

namespace ErdosSwarm.Erdos5

/-- Summing the von Mangoldt weights by the other factor of each product gives the sum of
Chebyshev's function at the integer quotients. -/
theorem log_factorial_eq_sum_psi_div (N : ℕ) :
    Real.log (N.factorial : ℝ) = ∑ k ∈ Icc 1 N, Chebyshev.psi ((N / k : ℕ) : ℝ) := by
  rw [Erdos30.log_factorial_eq_sum (le_refl N), ← sum_Ioc_mul_zeta_eq_sum,
    mul_comm (Λ : ArithmeticFunction ℝ), sum_Ioc_mul_eq_sum_sum,
    ← Icc_add_one_left_eq_Ioc, zero_add]
  refine sum_congr rfl fun k hk => ?_
  have hk0 : k ≠ 0 := Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hk).1
  simp [natCoe_apply, zeta_apply, hk0, Chebyshev.psi]

private noncomputable def quotientAverage (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  (∑ k ∈ Icc 1 N, f (N / k)) / N / Real.log N

private theorem log_nat_atTop : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem tendsto_psi_average :
    Tendsto (quotientAverage fun n => Chebyshev.psi n) atTop (𝓝 1) := by
  have herror := (Erdos30.tendsto_stirlingErr_div.sub_const 1).div_atTop log_nat_atTop
  have hlimit := (tendsto_const_nhds (x := (1 : ℝ))).add herror
  rw [add_zero] at hlimit
  apply hlimit.congr'
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with N hN
  have hlog : Real.log (N : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hN)).ne'
  have hfac : Real.log (N.factorial : ℝ) / N =
      Real.log N - 1 + Erdos30.stirlingErr N / N := by
    simpa using Erdos30.log_factorial_mul_div 1 N (by decide) (by omega)
  rw [quotientAverage, ← log_factorial_eq_sum_psi_div, hfac]
  field_simp
  ring

private theorem tendsto_quotient_average :
    Tendsto (quotientAverage fun n => (n : ℝ)) atTop (𝓝 1) := by
  have hsmall := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop log_nat_atTop
  have hbounds : ∀ᶠ N : ℕ in atTop,
      1 - 1 / Real.log N ≤ quotientAverage (fun n => (n : ℝ)) N ∧
      quotientAverage (fun n => (n : ℝ)) N ≤ 1 + 1 / Real.log N := by
    filter_upwards [eventually_gt_atTop (1 : ℕ)] with N hN
    have hNR : 1 < (N : ℝ) := by exact_mod_cast hN
    have hpos : 0 < (N : ℝ) := zero_lt_one.trans hNR
    have hlog := Real.log_pos hNR
    have hsum : ∑ k ∈ Icc 1 N, (N : ℝ) / k = N * (harmonic N : ℝ) := by
      simp [harmonic_eq_sum_Icc, mul_sum, div_eq_mul_inv]
    have hlower : (N : ℝ) * (harmonic N : ℝ) - N ≤
        ∑ k ∈ Icc 1 N, ((N / k : ℕ) : ℝ) := by
      calc
        _ = ∑ k ∈ Icc 1 N, ((N : ℝ) / k - 1) := by simp [sum_sub_distrib, hsum]
        _ ≤ _ := by
          refine sum_le_sum fun k _ => ?_
          have h := Nat.lt_floor_add_one ((N : ℝ) / k)
          rw [Nat.floor_div_eq_div] at h
          linarith
    have hupper : ∑ k ∈ Icc 1 N, ((N / k : ℕ) : ℝ) ≤ N * (harmonic N : ℝ) := by
      rw [← hsum]
      exact sum_le_sum fun _ _ => Nat.cast_div_le
    have hh : Real.log (N : ℝ) ≤ harmonic N := by
      simpa using log_le_harmonic_floor (N : ℝ) hpos.le
    unfold quotientAverage
    constructor
    · rw [le_div_iff₀ hlog, sub_mul, one_mul, div_mul_cancel₀ _ hlog.ne', le_div_iff₀ hpos]
      nlinarith [mul_le_mul_of_nonneg_left hh hpos.le]
    · rw [div_le_iff₀ hlog, add_mul, one_mul, div_mul_cancel₀ _ hlog.ne', div_le_iff₀ hpos]
      nlinarith [mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) hpos.le]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hsmall)
    (by simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hsmall)
    (hbounds.mono fun _ h => h.1) (hbounds.mono fun _ h => h.2)

private theorem tendsto_linear_average (c : ℝ) :
    Tendsto (quotientAverage fun n => c * (n : ℝ)) atTop (𝓝 c) := by
  have h := tendsto_quotient_average.const_mul c
  rw [mul_one] at h
  refine h.congr fun N => ?_
  simp only [quotientAverage, ← mul_sum]
  ring

/-- On summing an eventual comparison at all the integer quotients, the finitely many
exceptional arguments contribute at most a constant per summand. -/
private theorem average_limit_le {f g : ℕ → ℝ} {a b : ℝ}
    (hf : Tendsto (quotientAverage f) atTop (𝓝 a))
    (hg : Tendsto (quotientAverage g) atTop (𝓝 b)) (hfg : ∀ᶠ n in atTop, f n ≤ g n) :
    a ≤ b := by
  have hb : atTop.IsBoundedUnder (· ≤ ·) (fun n => f n - g n) :=
    ⟨0, hfg.mono fun n hn => sub_nonpos.mpr hn⟩
  obtain ⟨C, hC⟩ := hb.bddAbove_range
  have hlimit := hg.add ((tendsto_const_nhds (x := C)).div_atTop log_nat_atTop)
  rw [add_zero] at hlimit
  apply le_of_tendsto_of_tendsto hf hlimit
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with N hN
  have hNR : 1 < (N : ℝ) := by exact_mod_cast hN
  have hpos : 0 < (N : ℝ) := zero_lt_one.trans hNR
  have hsum : ∑ k ∈ Icc 1 N, f (N / k) ≤ ∑ k ∈ Icc 1 N, (g (N / k) + C) := by
    refine sum_le_sum fun k _ => ?_
    exact (sub_le_iff_le_add').mp (hC (Set.mem_range_self (N / k)))
  simp only [sum_add_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hsum
  calc
    quotientAverage f N ≤ ((∑ k ∈ Icc 1 N, g (N / k)) + N * C) / N / Real.log N := by
      exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hsum hpos.le)
        (Real.log_pos hNR).le
    _ = quotientAverage g N + C / Real.log N := by
      simp [quotientAverage, add_div, hpos.ne']

/-- For every positive tolerance, the lower comparison of slope `1 - ε` holds for arbitrarily
large integer arguments. -/
theorem frequently_one_sub_mul_le_psi {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ N : ℕ in atTop, (1 - ε) * N ≤ Chebyshev.psi N := by
  by_contra h
  have hle := average_limit_le tendsto_psi_average (tendsto_linear_average (1 - ε))
    ((not_frequently.mp h).mono fun _ hn => (lt_of_not_ge hn).le)
  linarith

/-- For every positive tolerance, the upper comparison of slope `1 + ε` holds for arbitrarily
large integer arguments. -/
theorem frequently_psi_le_one_add_mul {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ N : ℕ in atTop, Chebyshev.psi N ≤ (1 + ε) * N := by
  by_contra h
  have hle := average_limit_le (tendsto_linear_average (1 + ε)) tendsto_psi_average
    ((not_frequently.mp h).mono fun _ hn => (lt_of_not_ge hn).le)
  linarith

end ErdosSwarm.Erdos5

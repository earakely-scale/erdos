import ErdosSwarm.Erdos30PrimePowerIntervals
import ErdosSwarm.Erdos30PsiBounds
import ErdosSwarm.Erdos30Stirling

/-!
# Unconditional partial bounds for Erdős #30 from two Chebyshev intervals

The lower bound on `ψ` allows every slope below `C/30`, and the upper bound allows
every slope above `3*C/77`, where `C` is the positive Stirling constant. The ratio
`(C/30)/(3*C/77)` equals `77/90`. For each fixed `0 < r < 77/90`, the difference
`ψ(x) − ψ(r*x)` eventually exceeds a positive multiple of `x`. Since `ψ(x) − θ(x) = O(√x)`, the interval
`(r*x, x]` eventually contains a prime. The Sidon endpoint lemma then gives
`√(77/90) ≤ liminf (h(N) / √N)`.

Bailleul and Riblet recall the classical lower coefficient `1` for intervals.
[Bailleul–Riblet, equation (1)](https://arxiv.org/abs/2605.03181)
-/

namespace ErdosSwarm.Erdos30

open Chebyshev Filter

private theorem exists_prime_of_theta_lt {a b : ℝ} (ha : 0 ≤ a) (h : θ a < θ b) :
    ∃ p : ℕ, p.Prime ∧ a < (p : ℝ) ∧ (p : ℝ) ≤ b := by
  have hab : a < b := lt_of_not_ge fun hba => h.not_ge (theta_mono hba)
  have hne : Nat.primesLE ⌊a⌋₊ ≠ Nat.primesLE ⌊b⌋₊ := by
    intro heq
    simp only [theta_eq_sum_primesLE, heq, lt_self_iff_false] at h
  obtain ⟨p, hpb, hpa⟩ := Finset.exists_of_ssubset
    (lt_of_le_of_ne (Nat.primesLE_mono (Nat.floor_mono hab.le)) hne)
  obtain ⟨hpb, hp⟩ := Nat.mem_primesLE.mp hpb
  refine ⟨p, hp, lt_of_not_ge ?_, (Nat.le_floor_iff (ha.trans hab.le)).mp hpb⟩
  exact fun hle => hpa (Nat.mem_primesLE.mpr ⟨Nat.le_floor hle, hp⟩)

/-- Eventual slopes below `A` and above `B` for `ψ` give a prime in `(r*x, x]`
whenever `r * B < A`. The strict margin absorbs the contribution of higher prime powers. -/
theorem eventually_exists_prime_of_psi_slopes {r A B : ℝ} (hr : 0 < r) (hgap : r * B < A)
    (hlower : ∀ L < A, ∀ᶠ x : ℝ in atTop, L * x ≤ ψ x)
    (hupper : ∀ U > B, ∀ᶠ x : ℝ in atTop, ψ x ≤ U * x) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ r * x < (p : ℝ) ∧ (p : ℝ) ≤ x := by
  obtain ⟨U, hU, hrU⟩ := exists_between ((lt_div_iff₀' hr).mpr hgap)
  obtain ⟨L, hrL, hL⟩ := exists_between ((lt_div_iff₀' hr).mp hrU)
  have hrx : Tendsto (fun x : ℝ => r * x) atTop atTop := tendsto_id.const_mul_atTop hr
  obtain ⟨K, hK⟩ := psi_sub_theta_le_mul_sqrt
  filter_upwards [hlower L hL, hrx.eventually (hupper U hU), eventually_gt_atTop (0 : ℝ),
    Real.tendsto_sqrt_atTop.eventually (eventually_gt_atTop (K / (L - r * U)))]
    with x hl hu hx hsqrt
  have herr : K * Real.sqrt x < (L - r * U) * x := calc
    K * Real.sqrt x < ((L - r * U) * Real.sqrt x) * Real.sqrt x :=
      mul_lt_mul_of_pos_right ((div_lt_iff₀' (sub_pos.mpr hrL)).mp hsqrt) (Real.sqrt_pos.mpr hx)
    _ = _ := by rw [mul_assoc, Real.mul_self_sqrt hx.le]
  have hjump : θ (r * x) < θ x := calc
    θ (r * x) ≤ ψ (r * x) := theta_le_psi _
    _ ≤ U * (r * x) := hu
    _ < θ x := by linarith only [hl, herr, hK x]
  exact exists_prime_of_theta_lt (mul_nonneg hr.le hx.le) hjump

/-- For every fixed `0 < r < 77/90`, each sufficiently large real `x` has a prime power
in `[r*x, x]`. -/
theorem eventually_exists_isPrimePow_mul_le_of_two_intervals {r : ℝ}
    (hr : 0 < r) (hr' : r < 77 / 90) :
    ∀ᶠ x : ℝ in atTop, ∃ q : ℕ, IsPrimePow q ∧ r * x ≤ (q : ℝ) ∧ (q : ℝ) ≤ x := by
  let C := 14 * Real.log 2 + 9 * Real.log 3 + 5 * Real.log 5
  have hC : 0 < C := chebyshev_const_pos
  have hgap : r * (3 * C / 77) < C / 30 := calc
    r * (3 * C / 77) < (77 / 90) * (3 * C / 77) :=
      mul_lt_mul_of_pos_right hr' (by positivity)
    _ = C / 30 := by ring
  filter_upwards [eventually_exists_prime_of_psi_slopes hr hgap
    (fun _ => eventually_mul_le_psi tendsto_chebyshevLogRatio_div)
    (fun _ => eventually_psi_le_mul_of_two_intervals tendsto_chebyshevLogRatio_div)]
    with x ⟨p, hp, hlo, hhi⟩
  exact ⟨p, hp.isPrimePow, hlo.le, hhi⟩

/-- Unconditional lower bound for the normalized Sidon maximum in Erdős #30. -/
theorem sqrt_77_div_90_le_liminf_h_div_sqrt :
    Real.sqrt (77 / 90 : ℝ) ≤
      liminf (fun N : ℕ => (_root_.Erdos30.h N : ℝ) / Real.sqrt N) atTop :=
  sqrt_le_liminf_h_div_sqrt_of_primePow_intervals_lt (by norm_num)
    fun _ hr hr' => eventually_exists_isPrimePow_mul_le_of_two_intervals hr hr'

/-- An unconditional partial lower bound for Erdős #30, below the known liminf of one.
The prime-power interval theorem applies at `5/6` itself since `5/6 < 77/90`. -/
theorem sqrt_five_sixths_le_liminf_h_div_sqrt :
    Real.sqrt (5 / 6 : ℝ) ≤
      liminf (fun N : ℕ => (_root_.Erdos30.h N : ℝ) / Real.sqrt N) atTop :=
  sqrt_le_liminf_h_div_sqrt_of_primePow_intervals (5 / 6) (by norm_num)
    (eventually_exists_isPrimePow_mul_le_of_two_intervals (by norm_num) (by norm_num))

end ErdosSwarm.Erdos30

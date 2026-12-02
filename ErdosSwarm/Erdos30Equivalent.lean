import ErdosSwarm.Erdos30Limsup

/-!
# Asymptotic bounds for the maximum size of a Sidon subset of `[1, N]`

Bertrand's postulate gives a lower bound of `1 / √2` for the limit inferior of
`h N / √N`. The Erdős–Turán estimate `h_le_sqrt_add_two_mul` gives the upper
bound through `limsup_h_div_sqrt`. Assuming primes in every sufficiently large
relative interval, Singer's lower bound then gives `h N ~ √N`.
-/

namespace ErdosSwarm.Erdos30

open Asymptotics Filter

local notation "h" => _root_.Erdos30.h

/-- The largest Sidon subset of `[1, N]` has order of magnitude `√N`. -/
theorem isTheta_h_sqrt :
    (fun N : ℕ => (h N : ℝ)) =Θ[atTop] fun N : ℕ => Real.sqrt N := by
  constructor
  · refine isBigO_iff.mpr ⟨2, .of_forall fun N => ?_⟩
    simpa only [Real.norm_natCast, Real.norm_of_nonneg (Real.sqrt_nonneg _)] using h_le_two_sqrt N
  · refine isBigO_iff.mpr ⟨3, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hpos : (1 : ℝ) ≤ h N := by exact_mod_cast one_le_h N hN
    have hsqrt : Real.sqrt N ≤ Real.sqrt (2 * N + 1) :=
      Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) N])
    simp only [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_natCast]
    linarith only [hsqrt, sqrt_two_mul_add_one_le_h N, hpos]

private theorem isBoundedUnder_h_div_sqrt :
    IsBoundedUnder (· ≤ ·) atTop (fun N : ℕ => (h N : ℝ) / Real.sqrt N) :=
  isBoundedUnder_of_eventually_le (a := 2) (.of_forall fun N =>
    div_le_of_le_mul₀ (Real.sqrt_nonneg _) (by norm_num) (h_le_two_sqrt N))

/-- The Bertrand lower bound gives `liminf h(N) / √N ≥ 1 / √2`. -/
theorem inv_sqrt_two_le_liminf_h_div_sqrt :
    1 / Real.sqrt 2 ≤ liminf (fun N : ℕ => (h N : ℝ) / Real.sqrt N) atTop := by
  let lower (N : ℕ) := 1 / Real.sqrt 2 - (1 / 2) / Real.sqrt N
  have hsqrt : Tendsto (fun N : ℕ => Real.sqrt N) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto lower atTop (nhds (1 / Real.sqrt 2)) := by
    simpa [lower] using tendsto_const_nhds.sub (hsqrt.const_div_atTop (1 / 2))
  have hle : ∀ᶠ N : ℕ in atTop, lower N ≤ (h N : ℝ) / Real.sqrt N := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hpos := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN : (0 : ℝ) < N)
    have hroot : Real.sqrt 2 * Real.sqrt N ≤ Real.sqrt (2 * N + 1) := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by linarith)
    dsimp only [lower]
    rw [le_div_iff₀ hpos, sub_mul, div_mul_cancel₀ _ hpos.ne', ← Real.sqrt_div_self']
    linarith only [hroot, sqrt_two_mul_add_one_le_h N]
  calc
    1 / Real.sqrt 2 = liminf lower atTop := hlim.liminf_eq.symm
    _ ≤ _ := liminf_le_liminf hle hlim.isBoundedUnder_ge
      isBoundedUnder_h_div_sqrt.isCoboundedUnder_ge

/-- Conditional on primes in sufficiently large intervals `[(1 - δ) x, x]` for every
`δ > 0`, the maximum Sidon subset size is asymptotic to `√N`. -/
theorem isEquivalent_sqrt_of_relative_prime_intervals
    (hprimes : ∀ δ > (0 : ℝ), ∀ᶠ x : ℝ in atTop,
      ∃ p : ℕ, p.Prime ∧ (1 - δ) * x ≤ (p : ℝ) ∧ (p : ℝ) ≤ x) :
    type_of% @_root_.Erdos30.erdos_30.variants.isEquivalent_sqrt := by
  apply isEquivalent_of_tendsto_one
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨b, hab, hb⟩ := exists_between ha
    filter_upwards [singer_of_relative_prime_intervals hprimes (1 - b) (sub_pos.mpr hb),
      eventually_gt_atTop 0] with N hlower hN
    rw [sub_sub_cancel] at hlower
    exact hab.trans_le ((le_div_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN))).mpr hlower)
  · intro b hb
    exact eventually_lt_of_limsup_lt (limsup_h_div_sqrt.trans_lt hb) isBoundedUnder_h_div_sqrt

end ErdosSwarm.Erdos30

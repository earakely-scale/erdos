import ErdosSwarm.Erdos530Gap.WindowProfiles

/-!
# The five-window comparison for Erdős #530

The missing-tent estimate and the local count involve the same boundary
profile. Subtracting it before applying Cauchy–Schwarz preserves the cross term
in the row's squared integral. This is the discrete-to-integral inequality in
the appendix of `experiments/erdos530/paper/gap.tex`.
-/

namespace ErdosSwarm.Erdos530Gap

open Finset MeasureTheory WindowAnalysis

noncomputable section

/-- Integrate the whole score-minus-boundary function against the smoothed
density, and then transfer it back to the atoms. -/
private theorem correctedKernel_lower {M : ℕ} {S : Finset ℕ} (hS : S ⊆ host M) {τ κ z : ℝ}
    (hτ : 0 < τ) (hκ : κ = S.card / Real.sqrt M) (hκ' : κ ≤ 1)
    (hE : (∫ v, (density M S (τ / 10 ^ 10) v - κ) ^ 2 ∂unitVolume) ≤ (2001 / 1000) * τ) :
    let Φ := correctedKernel τ κ z
    κ * ((∫ v, Φ v ∂unitVolume) / τ) -
      (4 * Row.peak + 2 * Row.ramp 0 / 48) * (2 * (1 / 100000 : ℝ) ^ 2 + 3 / 100000) -
      Real.sqrt ((2001 / 1000) * Row.varianceBound τ κ z) ≤ atom M S Φ / τ := by
  let Φ := correctedKernel τ κ z
  let l := τ / 10 ^ 10
  let f := density M S l
  obtain ⟨hΦ, hb⟩ := correctedKernel_movement (z := z) hS hτ hκ hκ' hE
  change MemLp Φ ⊤ unitVolume at hΦ
  have hc : MemLp (fun v => f v - κ) ⊤ unitVolume := (density_mem M S l).sub (memLp_const _)
  have cs := product_cauchy hc hΦ
  let I₂ := ∫ v, Φ v ^ 2 ∂unitVolume
  have hi : 0 ≤ I₂ := integral_nonneg (fun v => sq_nonneg (Φ v))
  have var : Row.varianceBound τ κ z = I₂ / τ := by
    unfold I₂ Row.varianceBound
    rw [unit_integral]
    congr 1
    apply intervalIntegral.integral_congr
    intro y _
    dsimp only [Φ, correctedKernel, boundary]
    ring
  have cov : |∫ v, (f v - κ) * Φ v ∂unitVolume| ≤ τ * Real.sqrt ((2001 / 1000) * Row.varianceBound τ κ z) := by
    apply cs.trans
    change Real.sqrt (_ * I₂) ≤ _
    calc
      _ ≤ Real.sqrt (((2001 / 1000) * τ) * I₂) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hE hi)
      _ = _ := by
        rw [var, show ((2001 / 1000) * τ) * I₂ = τ ^ 2 * ((2001 / 1000) * (I₂ / τ)) by field_simp,
          Real.sqrt_mul (sq_nonneg τ), Real.sqrt_sq hτ.le]
  have split (v : ℝ) : f v * Φ v = (f v - κ) * Φ v + κ * Φ v := by ring
  have hf : (∫ v, f v * Φ v ∂unitVolume) =
      (∫ v, (f v - κ) * Φ v ∂unitVolume) + κ * (∫ v, Φ v ∂unitVolume) := by
    simp only [split, integral_add (product_integrable hc hΦ) ((hΦ.integrable le_top).const_mul κ),
      integral_const_mul]
  have hmove := (le_abs_self _).trans hb
  change (∫ v, f v * Φ v ∂unitVolume) - atom M S Φ ≤ _ at hmove
  rw [hf] at hmove
  dsimp only
  apply (le_div_iff₀ hτ).mpr
  have cancel : ((∫ v, Φ v ∂unitVolume) / τ) * τ = (∫ v, Φ v ∂unitVolume) := div_mul_cancel₀ _ hτ.ne'
  linarith only [(abs_le.mp cov).1, hmove, congrArg (κ * ·) cancel]

private theorem normalized_missing {M : ℕ} (hM : 0 < M) {S : Finset ℕ} (hS : S ⊆ host M)
    (hsid : IsSidon (S : Set ℕ)) {τ κ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1 / 100)
    (hm : 10 ^ 14 / τ ^ 2 ≤ Real.sqrt M) (hk : κ = S.card / Real.sqrt M)
    (hlo : 1 - τ ≤ κ) (hhi : κ ≤ 1) :
    Row.missing M τ S / ((Real.sqrt M) ^ 2 * τ ^ 2) ≤
      (70623 / 625) / (2 * 10 ^ 14) + 18785187 / 20000 + κ ^ 2 * (-48340875795333 / 16000000000) +
      κ / τ * atom M S (boundary τ) := by
  let m := Real.sqrt M
  have hm0 : 0 < m := Real.sqrt_pos.mpr (by exact_mod_cast hM)
  have hM' : (M : ℝ) = m ^ 2 := (Real.sq_sqrt (by positivity)).symm
  have heq : (S.card : ℝ) = κ * m := by rw [hk]; exact (div_mul_cancel₀ _ hm0.ne').symm
  have hsum : (∑ i ∈ S, boundary τ (Row.position M i)) = atom M S (boundary τ) * m :=
    (div_mul_cancel₀ _ hm0.ne').symm
  have raw := missing_le hM hS hsid hτ hτ'
  rw [hM', heq, hsum] at raw
  have norm : Row.missing M τ S / (m ^ 2 * τ ^ 2) ≤
      κ / (m * τ ^ 2) * (70623 / 625) / 2 + (1 - κ ^ 2) / (2 * τ) * (18785187 / 20000) +
      κ ^ 2 * (-48340875795333 / 16000000000) + κ / τ * atom M S (boundary τ) := by
    apply (div_le_iff₀ (by positivity)).mpr
    refine raw.trans_eq ?_
    field_simp
  have hscale : 10 ^ 14 ≤ m * τ ^ 2 := (div_le_iff₀ (sq_pos_of_pos hτ)).mp hm
  have diag : κ / (m * τ ^ 2) ≤ 1 / 10 ^ 14 := by
    calc
      _ ≤ 1 / (m * τ ^ 2) := div_le_div_of_nonneg_right hhi (by positivity)
      _ ≤ _ := one_div_le_one_div_of_le (by norm_num) hscale
  have deficitTerm : (1 - κ ^ 2) / (2 * τ) ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have h := sq_le_sq' (by linarith : -κ ≤ 1 - τ) hlo
    nlinarith only [h, sq_nonneg τ]
  exact norm.trans (by linarith only [diag, deficitTerm])

/-- The appendix's discrete-to-integral comparison for the fixed five-window
row. Both endpoint ramps remain inside the same squared integrand as the local
kernel. -/
theorem window_comparison {M x : ℕ} {τ : ℝ} {S : Finset ℕ}
    (hτ : 0 < τ) (hτ' : τ ≤ 1 / 100) (hm : 10 ^ 14 / τ ^ 2 ≤ Real.sqrt M)
    (hS : S ⊆ host M) (hsid : IsSidon (S : Set ℕ)) (hk : S.card = seedSize M τ)
    (hx : x ∈ exceptional M τ S) (hleft : 2 * x ≤ M + 1) :
    Row.lowerScore τ (S.card / Real.sqrt M) (Row.position M x) ≤
      (Row.score M τ S x - Row.missing M τ S / (48 * τ * Real.sqrt M)) /
        (τ * Real.sqrt M) := by
  let m := Real.sqrt M
  let κ := S.card / m
  let z := Row.position M x
  let Φ := correctedKernel τ κ z
  have hx₁ := (mem_Icc.mp (mem_sdiff.mp (mem_filter.mp hx).1).1).1
  have hM : 0 < M := by omega
  have hm₀ : 0 < m := Real.sqrt_pos.mpr (by exact_mod_cast hM)
  have hτm : 1 ≤ τ * m := by
    have hscale := (div_le_iff₀ (sq_pos_of_pos hτ)).mp hm
    have hsq : τ ^ 2 ≤ τ := by nlinarith only [mul_nonneg hτ.le (show 0 ≤ 1 - τ by linarith)]
    linarith only [hscale, mul_le_mul_of_nonneg_left hsq hm₀.le]
  have hlo : 1 - τ ≤ κ := (le_div_iff₀ hm₀).mpr (hk ▸ Nat.le_ceil _)
  have hhi : κ ≤ 1 := by
    have hc : (S.card : ℝ) < (1 - τ) * m + 1 := hk ▸ Nat.ceil_lt_add_one (mul_nonneg (by linarith) hm₀.le)
    exact (div_le_iff₀ hm₀).mpr (by linarith only [hc, hτm])
  have hE := density_error hS hsid hτ hτ' hm hlo hhi
  have localBound := correctedKernel_lower (z := z) hS hτ (κ := κ) rfl hhi hE
  have Q := normalized_missing hM hS hsid hτ hτ' hm rfl hlo hhi
  have hΦ := (correctedKernel_movement (z := z) hS hτ (κ := κ) rfl hhi hE).1
  change MemLp Φ ⊤ unitVolume at hΦ
  have hP : Integrable (boundary τ) unitVolume := by
    have h : Continuous (boundary τ) := by unfold boundary; fun_prop
    exact (h.intervalIntegrable 0 1).1
  have mass : (∫ v, Φ v ∂unitVolume) / τ = Row.integralKernel τ z - κ / 48 * (512539084257 / 80000000) := by
    have pt (v : ℝ) : Row.localKernel τ z v = Φ v + κ / 48 * boundary τ v := by
      dsimp [Φ, correctedKernel]; ring
    have eq : (∫ v, Row.localKernel τ z v ∂unitVolume) =
        (∫ v, Φ v ∂unitVolume) + κ / 48 * (τ * (512539084257 / 80000000)) := by
      simp only [pt, integral_add (hΦ.integrable le_top) (hP.const_mul _), integral_const_mul]
      rw [unit_integral (boundary τ), boundary_integral hτ hτ']
    unfold Row.integralKernel
    rw [← unit_integral, eq]
    field_simp
    ring
  have sample : atom M S Φ / τ = Row.score M τ S x / (τ * m) - (κ / τ * atom M S (boundary τ)) / 48 := by
    unfold atom Row.score
    simp only [Φ, correctedKernel, sum_sub_distrib, ← mul_sum, z]
    change _ / m / τ = _ / (τ * m) - (κ / τ * (_ / m)) / 48
    field_simp
  change κ * ((∫ v, Φ v ∂unitVolume) / τ) - _ - _ ≤ atom M S Φ / τ at localBound
  rw [mass, sample] at localBound
  have rhs : (Row.score M τ S x - Row.missing M τ S / (48 * τ * m)) / (τ * m) =
      Row.score M τ S x / (τ * m) - (Row.missing M τ S / (m ^ 2 * τ ^ 2)) / 48 := by
    field_simp
  have hκ0 : 0 ≤ κ := by dsimp [κ]; positivity
  have hk2 : κ ^ 2 ≤ 1 := by nlinarith only [mul_nonneg hκ0 (sub_nonneg.mpr hhi), hhi]
  change Row.lowerScore τ κ z ≤ (Row.score M τ S x - Row.missing M τ S / (48 * τ * m)) / (τ * m)
  rw [rhs]
  unfold Row.lowerScore Row.smoothingError
  change Row.missing M τ S / (m ^ 2 * τ ^ 2) ≤ _ at Q
  linarith only [localBound, Q, hk2]

end

end ErdosSwarm.Erdos530Gap

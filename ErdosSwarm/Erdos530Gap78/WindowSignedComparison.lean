import ErdosSwarm.Erdos530Gap.WindowComparison
import ErdosSwarm.Erdos530Gap78.WindowSigned

/-!
# The five-window comparison with signed multiplicities (Erdős #530, brief B3d)

`experiments/erdos530/upper-deletion-constant/NOTES.md` §4, "Passing the uniform window
certificate to `Q₀`". The accepted `Erdos530Gap.window_comparison` uses that the seed is
Sidon in two places: the missing-tent estimate and the squared norm of the smoothed
density. Here both are redone for an arbitrary finite `S ⊆ [1, M]`:

* `density_sq_le`, `density_error`: the smoothed density satisfies
  `∫ (f − κ)² ≤ (2001/1000) τ` as soon as the excess multiplicity
  `excess M S = ∑_d (r_S(d) − 1)₊` is at most `τ² M / (2·10¹⁴)`;
* `window_comparison_signed`: `Row.lowerScore τ κ z ≤ (F_x − Q₀/(48 τ m)) / (τ m)` with
  `Q₀ = signedMissing M τ S`, under that hypothesis on the excess.

The private lemmas of the accepted files are used through `open private`.
-/

namespace ErdosSwarm.Erdos530Gap78.WindowSigned

open Finset MeasureTheory ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Gap.WindowAnalysis

open private density_eq from ErdosSwarm.Erdos530Gap.WindowDensity

open private correctedKernel_lower from ErdosSwarm.Erdos530Gap.WindowComparison

noncomputable section

/-- The excess multiplicity `∑_{d>0} (r_S(d) − 1)₊` of the positive differences of `S`.
It vanishes for a Sidon set. -/
def excess (M : ℕ) (S : Finset ℕ) : ℕ :=
  ∑ d ∈ host M, ((differenceStarts S d).card - 1)

theorem neg_excess_le_signedTent (M : ℕ) (S : Finset ℕ) {h : ℝ} (hh : 0 < h) (hM : 0 < M) :
    -(excess M S : ℝ) ≤ signedTent M S h := by
  rw [signedTent, excess, Nat.cast_sum, ← sum_neg_distrib]
  apply sum_le_sum
  intro d _
  have hMh : (0 : ℝ) < M * h := mul_pos (by exact_mod_cast hM) hh
  have ht0 : 0 ≤ tent (M * h) d := le_max_right _ _
  have ht1 : tent (M * h) d ≤ 1 :=
    max_le (by have : (0 : ℝ) ≤ d / (M * h) := by positivity
               linarith) zero_le_one
  have hr : ((differenceStarts S d).card : ℝ) ≤
      1 + (((differenceStarts S d).card - 1 : ℕ) : ℝ) := by
    have : (differenceStarts S d).card ≤ 1 + ((differenceStarts S d).card - 1) := by omega
    exact_mod_cast this
  have h0 : (0 : ℝ) ≤ (((differenceStarts S d).card - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith [mul_nonneg (sub_nonneg.mpr hr) ht0, mul_nonneg h0 (sub_nonneg.mpr ht1)]

/-- The squared norm of the smoothed density of any finite set, with its excess
multiplicity. -/
theorem density_sq_le {M : ℕ} (hM : 0 < M) {S : Finset ℕ} (hS : S ⊆ host M)
    (hk : (S.card : ℝ) ≤ Real.sqrt M) {l : ℝ} (hl : 0 < l) :
    (∫ v, density M S l v ^ 2 ∂unitVolume) ≤
      (1 + l) * (1 + 1 / (Real.sqrt M * l) + 2 * (excess M S : ℝ) / (M * l)) := by
  let m := Real.sqrt M
  have hm : 0 < m := Real.sqrt_pos.mpr (by exact_mod_cast hM)
  have hM' : (M : ℝ) = m ^ 2 := (Real.sq_sqrt (by positivity)).symm
  have hp : 0 < 1 + l := by linarith
  have hE := energy_add_signed_le hM hS hl
  have hneg := mul_le_mul_of_nonneg_left (neg_excess_le_signedTent M S hl hM)
    (by positivity : 0 ≤ 2 * l)
  have upper : (∫ t, count M S l t ^ 2) ≤ m * l + M * l ^ 2 + 2 * l * (excess M S : ℝ) := by
    linarith only [hE, hneg, mul_le_mul_of_nonneg_right hk hl.le]
  calc
    _ = ((1 + l) / (m * l)) ^ 2 * (1 + l)⁻¹ * ∫ t, count M S l t ^ 2 := by
      rw [unit_integral]
      simp_rw [density_eq hl, mul_pow]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_sub
        (fun t => count M S l t ^ 2) hp.ne', mul_zero, zero_sub, mul_one, add_sub_cancel_right,
        smul_eq_mul, count_sq_interval hS]
      ring
    _ ≤ ((1 + l) / (m * l)) ^ 2 * (1 + l)⁻¹ *
        (m * l + M * l ^ 2 + 2 * l * (excess M S : ℝ)) := by gcongr
    _ = _ := by
      change _ = (1 + l) * (1 + 1 / (m * l) + 2 * (excess M S : ℝ) / (M * l))
      rw [hM']; field_simp; ring

/-- Subtracting the mean leaves squared error at most `2.001 τ` on the unit interval, for
any seed whose excess multiplicity is at most `τ² M / (2·10¹⁴)`. -/
theorem density_error {M : ℕ} {S : Finset ℕ} (hS : S ⊆ host M)
    {τ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1 / 100) (hm : 10 ^ 14 / τ ^ 2 ≤ Real.sqrt M)
    (hexc : 2 * 10 ^ 14 * (excess M S : ℝ) ≤ τ ^ 2 * M)
    (hκ : 1 - τ ≤ S.card / Real.sqrt M) (hκ' : S.card / Real.sqrt M ≤ 1) :
    let l := τ / 10 ^ 10
    let κ := S.card / Real.sqrt M
    (∫ v, (density M S l v - κ) ^ 2 ∂unitVolume) ≤ (2001 / 1000) * τ := by
  let m := Real.sqrt M
  let κ := S.card / m
  let l := τ / 10 ^ 10
  have hl : 0 < l := by dsimp [l]; positivity
  have hm0 : 0 < m := (div_pos (by norm_num : (0 : ℝ) < 10 ^ 14) (sq_pos_of_pos hτ)).trans_le hm
  have hM : 0 < M := by exact_mod_cast Real.sqrt_pos.mp hm0
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hk : (S.card : ℝ) ≤ m := by simpa using (div_le_iff₀ hm0).mp hκ'
  have hscale : 10 ^ 14 ≤ m * τ ^ 2 := (div_le_iff₀ (sq_pos_of_pos hτ)).mp hm
  have hinv : 1 / (m * l) ≤ τ / 10000 := by
    apply (div_le_iff₀ (mul_pos hm0 hl)).mpr
    dsimp [l]; linarith only [hscale]
  have hinv2 : 2 * (excess M S : ℝ) / (M * l) ≤ τ / 10000 := by
    apply (div_le_iff₀ (mul_pos hMr hl)).mpr
    dsimp [l]; linarith only [hexc]
  have hsq := density_sq_le hM hS hk hl
  have hnorm : (∫ v, density M S l v ^ 2 ∂unitVolume) ≤ 1 + τ / 1000 := by
    apply hsq.trans
    calc
      _ ≤ (1 + l) * (1 + τ / 10000 + τ / 10000) := by gcongr
      _ ≤ _ := by dsimp [l]; nlinarith only [hτ, hτ', mul_nonneg hτ.le (sub_nonneg.mpr hτ')]
  have hf := density_mem M S l
  have hf2 : Integrable (fun v => density M S l v ^ 2) unitVolume := by
    simpa only [sq] using (hf.mul' (r := ⊤) hf).integrable le_top
  have he (v : ℝ) : (density M S l v - κ) ^ 2 =
      density M S l v ^ 2 - (2 * κ) * density M S l v + κ ^ 2 := by ring
  change (∫ v, (density M S l v - κ) ^ 2 ∂unitVolume) ≤ _
  simp_rw [he]
  rw [integral_add (f := fun v => density M S l v ^ 2 - (2 * κ) * density M S l v)
    (g := fun _ => κ ^ 2) (hf2.sub ((hf.integrable le_top).const_mul _)) (integrable_const _),
    integral_sub hf2 ((hf.integrable le_top).const_mul _), integral_const_mul, density_mass hS hl]
  rw [unit_integral (fun _ => κ ^ 2), intervalIntegral.integral_const]
  change 1 - τ ≤ κ at hκ
  change _ - (2 * κ) * κ + _ ≤ _
  simp only [sub_zero, smul_eq_mul, one_mul]
  nlinarith only [hnorm, sq_le_sq' (by linarith [hκ, hτ'] : -(κ : ℝ) ≤ 1 - τ) hκ, sq_nonneg τ]

/-- The normalized form of `signedMissing_le`. -/
theorem normalized_signedMissing {M : ℕ} (hM : 0 < M) {S : Finset ℕ} (hS : S ⊆ host M)
    {τ κ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1 / 100)
    (hm : 10 ^ 14 / τ ^ 2 ≤ Real.sqrt M) (hk : κ = S.card / Real.sqrt M)
    (hlo : 1 - τ ≤ κ) (hhi : κ ≤ 1) :
    signedMissing M τ S / ((Real.sqrt M) ^ 2 * τ ^ 2) ≤
      (70623 / 625) / (2 * 10 ^ 14) + 18785187 / 20000 +
      κ ^ 2 * (-48340875795333 / 16000000000) + κ / τ * atom M S (boundary τ) := by
  let m := Real.sqrt M
  have hm0 : 0 < m := Real.sqrt_pos.mpr (by exact_mod_cast hM)
  have hM' : (M : ℝ) = m ^ 2 := (Real.sq_sqrt (by positivity)).symm
  have heq : (S.card : ℝ) = κ * m := by rw [hk]; exact (div_mul_cancel₀ _ hm0.ne').symm
  have hsum : (∑ i ∈ S, boundary τ (Row.position M i)) = atom M S (boundary τ) * m :=
    (div_mul_cancel₀ _ hm0.ne').symm
  have raw := signedMissing_le hM hS hτ hτ'
  rw [hM', heq, hsum] at raw
  have norm : signedMissing M τ S / (m ^ 2 * τ ^ 2) ≤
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

/-- The discrete-to-integral comparison of `Erdos530Gap.window_comparison` for a seed that
need not be Sidon: the missing weight is the signed count `Q₀ = signedMissing M τ S`, and
the seed's excess multiplicity is at most `τ² M / (2·10¹⁴)`. The point `x` is arbitrary. -/
theorem window_comparison_signed {M x : ℕ} {τ : ℝ} {S : Finset ℕ}
    (hτ : 0 < τ) (hτ' : τ ≤ 1 / 100) (hm : 10 ^ 14 / τ ^ 2 ≤ Real.sqrt M)
    (hS : S ⊆ host M) (hk : S.card = seedSize M τ)
    (hexc : 2 * 10 ^ 14 * (excess M S : ℝ) ≤ τ ^ 2 * M) :
    Row.lowerScore τ (S.card / Real.sqrt M) (Row.position M x) ≤
      (Row.score M τ S x - signedMissing M τ S / (48 * τ * Real.sqrt M)) /
        (τ * Real.sqrt M) := by
  let m := Real.sqrt M
  let κ := S.card / m
  let z := Row.position M x
  let Φ := correctedKernel τ κ z
  have hm₀ : 0 < m :=
    (div_pos (by norm_num : (0 : ℝ) < 10 ^ 14) (sq_pos_of_pos hτ)).trans_le hm
  have hM : 0 < M := by exact_mod_cast Real.sqrt_pos.mp hm₀
  have hτm : 1 ≤ τ * m := by
    have hscale := (div_le_iff₀ (sq_pos_of_pos hτ)).mp hm
    have hsq : τ ^ 2 ≤ τ := by nlinarith only [mul_nonneg hτ.le (show 0 ≤ 1 - τ by linarith)]
    linarith only [hscale, mul_le_mul_of_nonneg_left hsq hm₀.le]
  have hlo : 1 - τ ≤ κ := (le_div_iff₀ hm₀).mpr (hk ▸ Nat.le_ceil _)
  have hhi : κ ≤ 1 := by
    have hc : (S.card : ℝ) < (1 - τ) * m + 1 :=
      hk ▸ Nat.ceil_lt_add_one (mul_nonneg (by linarith) hm₀.le)
    exact (div_le_iff₀ hm₀).mpr (by linarith only [hc, hτm])
  have hE := density_error hS hτ hτ' hm hexc hlo hhi
  have localBound := correctedKernel_lower (z := z) hS hτ (κ := κ) rfl hhi hE
  have Q := normalized_signedMissing hM hS hτ hτ' hm rfl hlo hhi
  have hΦ := (correctedKernel_movement (z := z) hS hτ (κ := κ) rfl hhi hE).1
  change MemLp Φ ⊤ unitVolume at hΦ
  have hP : Integrable (boundary τ) unitVolume := by
    have h : Continuous (boundary τ) := by unfold boundary; fun_prop
    exact (h.intervalIntegrable 0 1).1
  have mass : (∫ v, Φ v ∂unitVolume) / τ =
      Row.integralKernel τ z - κ / 48 * (512539084257 / 80000000) := by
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
  have sample : atom M S Φ / τ =
      Row.score M τ S x / (τ * m) - (κ / τ * atom M S (boundary τ)) / 48 := by
    unfold atom Row.score
    simp only [Φ, correctedKernel, sum_sub_distrib, ← mul_sum, z]
    change _ / m / τ = _ / (τ * m) - (κ / τ * (_ / m)) / 48
    field_simp
  change κ * ((∫ v, Φ v ∂unitVolume) / τ) - _ - _ ≤ atom M S Φ / τ at localBound
  rw [mass, sample] at localBound
  have rhs : (Row.score M τ S x - signedMissing M τ S / (48 * τ * m)) / (τ * m) =
      Row.score M τ S x / (τ * m) - (signedMissing M τ S / (m ^ 2 * τ ^ 2)) / 48 := by
    field_simp
  have hκ0 : 0 ≤ κ := by dsimp [κ]; positivity
  have hk2 : κ ^ 2 ≤ 1 := by nlinarith only [mul_nonneg hκ0 (sub_nonneg.mpr hhi), hhi]
  change Row.lowerScore τ κ z ≤
    (Row.score M τ S x - signedMissing M τ S / (48 * τ * m)) / (τ * m)
  rw [rhs]
  unfold Row.lowerScore Row.smoothingError
  change signedMissing M τ S / (m ^ 2 * τ ^ 2) ≤ _ at Q
  linarith only [localBound, Q, hk2]

end

end ErdosSwarm.Erdos530Gap78.WindowSigned

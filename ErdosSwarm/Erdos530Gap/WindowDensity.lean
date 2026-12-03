import ErdosSwarm.Erdos530Gap.WindowRamps

/-!
# Smoothing a near-extremal Sidon set on the unit interval

An atom at `y` is spread uniformly from `y/(1+l)` to `(y+l)/(1+l)`.
The affine rescaling preserves its mass and places the entire interval in the
host. The exact real-width energy budget bounds the squared density error.
-/

namespace ErdosSwarm.Erdos530Gap.WindowAnalysis

open MeasureTheory Finset

noncomputable section

abbrev unitVolume : Measure ℝ := volume.restrict (Set.Ioc 0 1)

theorem unit_integral (F : ℝ → ℝ) : (∫ y, F y ∂unitVolume) = ∫ y in (0 : ℝ)..1, F y :=
  (intervalIntegral.integral_of_le zero_le_one).symm

def atom (M : ℕ) (S : Finset ℕ) (F : ℝ → ℝ) : ℝ :=
  (∑ a ∈ S, F (Row.position M a)) / Real.sqrt M

def spread (l y : ℝ) : Set ℝ := Set.Ioc (y / (1 + l)) ((y + l) / (1 + l))

def density (M : ℕ) (S : Finset ℕ) (l v : ℝ) : ℝ :=
  (1 + l) / (Real.sqrt M * l) * ∑ a ∈ S, (spread l (Row.position M a)).indicator (fun _ => 1) v

theorem density_mem (M : ℕ) (S : Finset ℕ) (l : ℝ) : MemLp (density M S l) ⊤ unitVolume :=
  (memLp_finsetSum S (fun i _ => (memLp_const (1 : ℝ)).indicator
    (show MeasurableSet (spread l (Row.position M i)) from measurableSet_Ioc))).const_mul _

theorem spread_subset {l y : ℝ} (hl : 0 < l) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    spread l y ⊆ Set.Ioc 0 1 := by
  have hp : 0 < 1 + l := by linarith
  exact Set.Ioc_subset_Ioc (div_nonneg hy.1 hp.le) ((div_le_iff₀ hp).mpr (by linarith [hy.2]))

theorem spread_order {l : ℝ} (hl : 0 < l) (y : ℝ) : y / (1 + l) ≤ (y + l) / (1 + l) :=
  div_le_div_of_nonneg_right (by linarith) (by linarith)

theorem spread_length (l y : ℝ) : (y + l) / (1 + l) - y / (1 + l) = l / (1 + l) := by
  ring

theorem density_test {M : ℕ} {S : Finset ℕ} (hS : S ⊆ host M) {l : ℝ} (hl : 0 < l)
    {F : ℝ → ℝ} (hF : Integrable F unitVolume) :
    (∫ v, density M S l v * F v ∂unitVolume) = (1 + l) / (Real.sqrt M * l) *
      ∑ a ∈ S, ∫ v in spread l (Row.position M a), F v := by
  let A (i : ℕ) := spread l (Row.position M i)
  have hA (i : ℕ) : MeasurableSet (A i) := measurableSet_Ioc
  have eq (v : ℝ) : density M S l v * F v =
      (1 + l) / (Real.sqrt M * l) * ∑ i ∈ S, (A i).indicator F v := by
    simp only [density, mul_assoc, sum_mul, A]
    congr 1
    apply sum_congr rfl
    intro i _
    by_cases hv : v ∈ spread l (Row.position M i) <;> simp [hv]
  simp_rw [eq]
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => hF.indicator (hA i))]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [integral_indicator (hA i), Measure.restrict_restrict (hA i),
    Set.inter_eq_left.mpr (spread_subset hl (position_mem (hS hi)))]

theorem density_mass {M : ℕ} {S : Finset ℕ} (hS : S ⊆ host M) {l : ℝ} (hl : 0 < l) :
    (∫ v, density M S l v ∂unitVolume) = S.card / Real.sqrt M := by
  have h := density_test hS hl (F := fun _ => (1 : ℝ)) (integrable_const _)
  have hp : 0 < 1 + l := by linarith
  simp only [mul_one, spread, setIntegral_const, Real.volume_real_Ioc, spread_length,
    max_eq_left (div_nonneg hl.le hp.le), smul_eq_mul, sum_const, nsmul_eq_mul] at h
  rw [h]; field_simp

private lemma density_eq {l : ℝ} (hl : 0 < l) (M : ℕ) (S : Finset ℕ) (v : ℝ) :
    density M S l v = (1 + l) / (Real.sqrt M * l) * count M S l ((1 + l) * v - l) := by
  have hp : 0 < 1 + l := by linarith
  unfold density count
  congr 1
  apply sum_congr rfl
  intro a _
  let y := Row.position M a
  have iff : v ∈ spread l y ↔ (1 + l) * v - l ∈ Set.Ioc (y - l) y := by
    simp only [spread, Set.mem_Ioc, div_lt_iff₀ hp, le_div_iff₀ hp]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  change (spread l y).indicator _ v = box l y _
  by_cases hv : v ∈ spread l y
  · simp only [box, Set.indicator_of_mem hv, Set.indicator_of_mem (iff.mp hv)]
  · simp only [box, Set.indicator_of_notMem hv, Set.indicator_of_notMem (iff.not.mp hv)]

theorem density_sq_le {M : ℕ} (hM : 0 < M) {S : Finset ℕ} (hS : S ⊆ host M)
    (hsid : IsSidon (S : Set ℕ)) (hk : (S.card : ℝ) ≤ Real.sqrt M) {l : ℝ} (hl : 0 < l) :
    (∫ v, density M S l v ^ 2 ∂unitVolume) ≤ (1 + l) * (1 + 1 / (Real.sqrt M * l)) := by
  let m := Real.sqrt M
  have hm : 0 < m := Real.sqrt_pos.mpr (by exact_mod_cast hM)
  have hM' : (M : ℝ) = m ^ 2 := (Real.sq_sqrt (by positivity)).symm
  have hp : 0 < 1 + l := by linarith
  have missing : 0 ≤ missingTent M S l := sum_nonneg fun _ _ => le_max_right _ _
  have hE := energy_add_missing_le hM hS hsid hl
  have upper : (∫ t, count M S l t ^ 2) ≤ m * l + M * l ^ 2 := by
    linarith only [hE, mul_nonneg (by positivity : 0 ≤ 2 * l) missing,
      mul_le_mul_of_nonneg_right hk hl.le]
  calc
    _ = ((1 + l) / (m * l)) ^ 2 * (1 + l)⁻¹ * ∫ t, count M S l t ^ 2 := by
      rw [unit_integral]
      simp_rw [density_eq hl, mul_pow]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_sub
        (fun t => count M S l t ^ 2) hp.ne', mul_zero, zero_sub, mul_one, add_sub_cancel_right,
        smul_eq_mul, count_sq_interval hS]
      ring
    _ ≤ ((1 + l) / (m * l)) ^ 2 * (1 + l)⁻¹ * (m * l + M * l ^ 2) := by gcongr
    _ = _ := by change _ = (1 + l) * (1 + 1 / (m * l)); rw [hM']; field_simp; ring

/-- Subtracting the mean leaves squared error at most `2.001 τ` on the unit interval. -/
theorem density_error {M : ℕ} {S : Finset ℕ} (hS : S ⊆ host M) (hsid : IsSidon (S : Set ℕ))
    {τ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1 / 100) (hm : 10 ^ 14 / τ ^ 2 ≤ Real.sqrt M)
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
  have hk : (S.card : ℝ) ≤ m := by simpa using (div_le_iff₀ hm0).mp hκ'
  have hscale : 10 ^ 14 ≤ m * τ ^ 2 := (div_le_iff₀ (sq_pos_of_pos hτ)).mp hm
  have hinv : 1 / (m * l) ≤ τ / 10000 := by
    apply (div_le_iff₀ (mul_pos hm0 hl)).mpr
    dsimp [l]; linarith only [hscale]
  have hsq := density_sq_le hM hS hsid hk hl
  have hnorm : (∫ v, density M S l v ^ 2 ∂unitVolume) ≤ 1 + τ / 1000 := by
    apply hsq.trans
    calc
      _ ≤ (1 + l) * (1 + τ / 10000) := by gcongr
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

end

end ErdosSwarm.Erdos530Gap.WindowAnalysis

import ErdosSwarm.Erdos955TotalRadius
import ErdosSwarm.Erdos955PrimeCofactor
import ErdosSwarm.Erdos955SmoothNumbers
import ErdosSwarm.Erdos955TranslatedPrimeSieve
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Subpolynomial interval covers for Erdős problem 955

In each multiplicative window, suppose the target can be covered by at most
`X ^ κ` closed intervals of total radius at most `δ * X`, for every positive
`κ` and `δ` and all sufficiently large `X`. We prove natural density zero
for the target and its aliquot preimage. This gives a special case of #955.

After removing smooth inputs and multiples of large prime squares, write
`n = m * p` with a large prime `p ∤ m`. On a fixed cofactor the output is
affine in `p`. A lower cutoff on the output gives a lower bound for its slope.
The translated prime sieve then bounds the contribution of each interval,
and the reciprocals of the cofactors have a harmonic sum.
-/

namespace ErdosSwarm.Erdos955

open Filter Finset
open _root_.Erdos955 (s)
open scoped Classical Topology

/-- Every multiplicative window eventually admits closed interval covers with
subpolynomial cardinality and arbitrarily small total relative radius. -/
def HasSubpolynomialIntervalCover (A : Set ℕ) : Prop :=
  ∀ D : ℕ, 0 < D → ∀ κ δ : ℝ, 0 < κ → 0 < δ → ∀ᶠ X : ℕ in atTop,
    ∃ C : Finset (ℝ × ℝ), (C.card : ℝ) ≤ (X : ℝ) ^ κ ∧ (∀ I ∈ C, 0 ≤ I.2) ∧
      (∑ I ∈ C, I.2) ≤ δ * X ∧ ∀ m ∈ A, X < D * m → m ≤ D * X →
        ∃ I ∈ C, |(m : ℝ) - I.1| ≤ I.2

/-- A sublogarithmic cover satisfies the subpolynomial cardinality constraint
for every positive exponent, independently of the total radius budget. -/
theorem HasSublogIntervalCover.hasSubpolynomialIntervalCover {A : Set ℕ}
    (hA : HasSublogIntervalCover A) : HasSubpolynomialIntervalCover A := by
  intro D hD κ δ hκ hδ
  filter_upwards [hA D hD (min κ δ) (lt_min hκ hδ)] with X hX
  obtain ⟨C, hc, hw, hsum, hcov⟩ := hX
  refine ⟨C, hc.trans ?_, hw, hsum.trans (mul_le_mul_of_nonneg_right (min_le_right ..)
    (Nat.cast_nonneg X)), hcov⟩
  calc
    _ ≤ κ * Real.log X := mul_le_mul_of_nonneg_right (min_le_left ..) (Real.log_natCast_nonneg X)
    _ ≤ _ := by simpa [mul_comm] using
                  (le_div_iff₀ hκ).mp (Real.log_natCast_le_rpow_div X hκ)

/-- Large prime factors whose cofactor row meets the output cutoff and interval. -/
noncomputable def bandPrimes (X Y D m : ℕ) (I : ℝ × ℝ) : Finset ℕ :=
  (Ioc Y X).filter fun p => p.Prime ∧ ¬p ∣ m ∧ m * p ≤ X ∧ X < D * s (m * p) ∧
    |(s (m * p) : ℝ) - I.1| ≤ I.2

/-- Above the lower output cutoff, the slope on a prime cofactor row is at
least `m / (2D)` as soon as the prime exceeds `2D`. -/
private theorem cofactor_le_mul_aliquot {m p X D : ℕ} (hp : p.Prime) (hpm : ¬p ∣ m)
    (hpD : 2 * D < p) (hnX : m * p ≤ X) (hscale : X < D * s (m * p)) :
    m ≤ 2 * D * s m := by
  have h := hnX.trans hscale.le
  rw [s_mul_prime_of_not_dvd hp hpm, sigma_one_eq_s_add] at h
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos p)
  nlinarith only [h, Nat.mul_le_mul_left m (show 2 * D + 1 ≤ p from hpD)]

/-- All primes in a nonempty cofactor band fit in one translated interval
whose length is controlled by the output radius and the cofactor. -/
theorem exists_interval_for_bandPrimes {X Y D m : ℕ} (hDY : 2 * D ≤ Y)
    (hm : 0 < m) (I : ℝ × ℝ) (hP : (bandPrimes X Y D m I).Nonempty) :
    ∃ u H : ℕ, (H : ℝ) ≤ 4 * D * I.2 / m + 1 ∧
      bandPrimes X Y D m I ⊆ (Ioc u (u + H)).filter fun p => p.Prime ∧ Y < p := by
  let P := bandPrimes X Y D m I
  let l := P.min' hP
  let b := P.max' hP
  have hl : l ∈ P := min'_mem ..
  have hb : b ∈ P := max'_mem ..
  obtain ⟨hlI, hlp, hlm, hlX, hlD, hlw⟩ := mem_filter.mp hl
  obtain ⟨_, hbp, hbm, _, _, hbw⟩ := mem_filter.mp hb
  have hlb : l ≤ b := le_max' _ _ hl
  have hlpos := hlp.pos
  have hslope := cofactor_le_mul_aliquot hlp hlm (hDY.trans_lt (mem_Ioc.mp hlI).1) hlX hlD
  have hslope' : (m : ℝ) ≤ 2 * D * s m := by exact_mod_cast hslope
  rw [s_mul_prime_of_not_dvd hlp hlm, Nat.cast_add, Nat.cast_mul] at hlw
  rw [s_mul_prime_of_not_dvd hbp hbm, Nat.cast_add, Nat.cast_mul] at hbw
  have hspan : ((b : ℝ) - l) * s m ≤ 2 * I.2 := by
    linarith only [(abs_le.mp hlw).1, (abs_le.mp hbw).2]
  have hgap : (b : ℝ) - l ≤ 4 * D * I.2 / m := by
    apply (le_div_iff₀ (Nat.cast_pos.mpr hm)).mpr
    calc
      _ ≤ ((b : ℝ) - l) * (2 * D * s m) := mul_le_mul_of_nonneg_left hslope'
        (sub_nonneg.mpr (Nat.cast_le.mpr hlb))
      _ = 2 * D * (((b : ℝ) - l) * s m) := by ring
      _ ≤ 2 * D * (2 * I.2) := mul_le_mul_of_nonneg_left hspan (by positivity)
      _ = _ := by ring
  let u := l - 1
  let H := b - u
  have hu : u + 1 = l := by dsimp [u]; omega
  have hb' : u + H = b := by dsimp [H]; omega
  have hH : (H : ℝ) ≤ 4 * D * I.2 / m + 1 := by
    have hu' : (u : ℝ) + 1 = l := by exact_mod_cast hu
    have hb'' : (u : ℝ) + H = b := by exact_mod_cast hb'
    linarith only [hu', hb'', hgap]
  have hsub : P ⊆ (Ioc u (u + H)).filter fun p => p.Prime ∧ Y < p := by
    intro p hp
    have hlp' : l ≤ p := min'_le _ _ hp
    have hpb : p ≤ b := le_max' _ _ hp
    obtain ⟨hpI, hprime, _⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, hb' ▸ hpb⟩, hprime, (mem_Ioc.mp hpI).1⟩
  exact ⟨u, H, hH, hsub⟩

private theorem card_bandPrimes_le {X Y D m : ℕ} (hY : 2 ≤ Y) (hDY : 2 * D ≤ Y)
    (hlog : 1 ≤ Real.log Y) (hm : 0 < m) (I : ℝ × ℝ) (hw : 0 ≤ I.2) :
    ((bandPrimes X Y D m I).card : ℝ) ≤
      (64 * D / Real.log Y) * I.2 * (m : ℝ)⁻¹ + 17 * Real.sqrt Y := by
  let P := bandPrimes X Y D m I
  have hl₀ : 0 < Real.log Y := zero_lt_one.trans_le hlog
  rcases P.eq_empty_or_nonempty with he | hP
  · change (P.card : ℝ) ≤ _
    rw [he, card_empty, Nat.cast_zero]
    positivity
  obtain ⟨u, H, hH, hsub⟩ := exists_interval_for_bandPrimes hDY hm I hP
  have hround : 16 / Real.log Y ≤ 16 * Real.sqrt Y := calc
    _ ≤ 16 := div_le_self (by norm_num) hlog
    _ ≤ _ := le_mul_of_one_le_right (by norm_num) (Real.one_le_sqrt.mpr
      (by exact_mod_cast (show 1 ≤ Y by omega)))
  calc
    (P.card : ℝ) ≤ _ := (Nat.cast_le.mpr (card_le_card hsub)).trans
      (card_prime_translated_interval_le hY u H)
    _ ≤ 16 * (4 * D * I.2 / m + 1) / Real.log Y + Real.sqrt Y := by gcongr
    _ = (64 * D / Real.log Y) * I.2 * (m : ℝ)⁻¹ + 16 / Real.log Y + Real.sqrt Y := by ring
    _ ≤ _ := by linarith only [hround]

/-- Outside smooth inputs and large prime squares, a positive input has a
prime factor above the cutoff that occurs exactly once. -/
theorem exists_prime_cofactor_outside_exceptions {X Y n : ℕ} (hnI : n ∈ Ioc 0 X)
    (hsmooth : n ∉ Nat.smoothNumbersUpTo X (Y + 1)) (hsq : n ∉ largePrimeSquareInputs X Y) :
    ∃ m ∈ Ioc 0 (X / (Y + 1)), ∃ p ∈ Ioc Y X, p.Prime ∧ ¬p ∣ m ∧ m * p = n := by
  obtain ⟨hn, hnX⟩ := mem_Ioc.mp hnI
  have hns : n ∉ Nat.smoothNumbers (Y + 1) := fun h =>
    hsmooth (Nat.mem_smoothNumbersUpTo.mpr ⟨hnX, h⟩)
  rw [Nat.mem_smoothNumbers'] at hns
  push Not at hns
  obtain ⟨p, hp, ⟨m, rfl⟩, hYp⟩ := hns
  have hm : 0 < m := Nat.pos_of_mul_pos_left hn
  have hmp : m * p ≤ X := (Nat.mul_comm m p).trans_le hnX
  refine ⟨m, mem_Ioc.mpr ⟨hm, (Nat.le_div_iff_mul_le (Nat.succ_pos Y)).mpr
    ((Nat.mul_le_mul_left m hYp).trans hmp)⟩, p, mem_Ioc.mpr
    ⟨hYp, (Nat.le_mul_of_pos_right p hm).trans hnX⟩, hp, ?_, Nat.mul_comm ..⟩
  exact fun hpm => hsq (mem_largePrimeSquareInputs.mpr
    ⟨hnI, p, hp, hYp, by simpa [pow_two] using Nat.mul_dvd_mul_left p hpm⟩)

/-- Count positive inputs through `X` whose output lies in a family of closed
intervals and exceeds `X / D`. The sieve's length term uses the sum of the
radii. Its remainder uses the number of intervals. -/
theorem card_aliquot_output_intervals_le_sieve {X Y D : ℕ} (hY : 2 ≤ Y)
    (hYX : Y ≤ X) (hDY : 2 * D ≤ Y) (hlog : 1 ≤ Real.log Y)
    (C : Finset (ℝ × ℝ)) (hw : ∀ I ∈ C, 0 ≤ I.2) :
    (((Ioc 0 X).filter fun n => X < D * s n ∧
      ∃ I ∈ C, |(s n : ℝ) - I.1| ≤ I.2).card : ℝ) ≤
      Real.sqrt X + 8 * X * Real.log Y / Real.log X + (X : ℝ) / Y +
      (64 * D / Real.log Y) * (∑ I ∈ C, I.2) * (1 + Real.log X) +
      (17 * C.card / Real.sqrt Y) * X := by
  let M := Ioc 0 (X / (Y + 1))
  let row (m : ℕ) := C.biUnion fun I => (bandPrimes X Y D m I).image (m * ·)
  have hsub : (Ioc 0 X).filter (fun n => X < D * s n ∧
      ∃ I ∈ C, |(s n : ℝ) - I.1| ≤ I.2) ⊆
      Nat.smoothNumbersUpTo X (Y + 1) ∪ largePrimeSquareInputs X Y ∪ M.biUnion row := by
    intro n hn
    obtain ⟨hnI, hscale, I, hI, hhit⟩ := mem_filter.mp hn
    by_cases hsmooth : n ∈ Nat.smoothNumbersUpTo X (Y + 1)
    · exact mem_union_left _ (mem_union_left _ hsmooth)
    by_cases hsq : n ∈ largePrimeSquareInputs X Y
    · exact mem_union_left _ (mem_union_right _ hsq)
    obtain ⟨m, hm, p, hpI, hp, hpm, rfl⟩ := exists_prime_cofactor_outside_exceptions hnI hsmooth hsq
    have hpP : p ∈ bandPrimes X Y D m I := mem_filter.mpr
      ⟨hpI, hp, hpm, (mem_Ioc.mp hnI).2, hscale, hhit⟩
    exact mem_union_right _ (mem_biUnion.mpr ⟨m, hm, mem_biUnion.mpr
      ⟨I, hI, mem_image.mpr ⟨p, hpP, rfl⟩⟩⟩)
  let K := 64 * (D : ℝ) / Real.log Y
  have hK : 0 ≤ K := div_nonneg (by positivity) (Real.log_natCast_nonneg Y)
  have hrow (m : ℕ) (hm : m ∈ M) :
      ((row m).card : ℝ) ≤ K * (∑ I ∈ C, I.2) * (m : ℝ)⁻¹ + C.card * (17 * Real.sqrt Y) := calc
    _ ≤ ∑ I ∈ C, (((bandPrimes X Y D m I).image (m * ·)).card : ℝ) := by
      exact_mod_cast card_biUnion_le (s := C) (t := fun I => (bandPrimes X Y D m I).image (m * ·))
    _ ≤ ∑ I ∈ C, (K * I.2 * (m : ℝ)⁻¹ + 17 * Real.sqrt Y) :=
      sum_le_sum fun I hI => (Nat.cast_le.mpr card_image_le).trans
        (card_bandPrimes_le hY hDY hlog (mem_Ioc.mp hm).1 I (hw I hI))
    _ = _ := by rw [sum_add_distrib, ← sum_mul, ← mul_sum, sum_const, nsmul_eq_mul]
  have hhar : ∑ m ∈ M, (m : ℝ)⁻¹ ≤ 1 + Real.log X := calc
    _ ≤ ∑ m ∈ Icc 1 X, (m : ℝ)⁻¹ := by
      apply sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
      exact fun m hm => mem_Icc.mpr ⟨(mem_Ioc.mp hm).1, (mem_Ioc.mp hm).2.trans (Nat.div_le_self ..)⟩
    _ = (harmonic X : ℝ) := by simp [harmonic_eq_sum_Icc]
    _ ≤ _ := harmonic_le_one_add_log _
  have hy₀ : 0 < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hM : (M.card : ℝ) ≤ (X : ℝ) / Y := calc
    _ = (↑(X / (Y + 1)) : ℝ) := by simp [M]
    _ ≤ (X : ℝ) / ((Y : ℝ) + 1) := by exact_mod_cast (Nat.cast_div_le (α := ℝ) (m := X) (n := Y + 1))
    _ ≤ _ := div_le_div_of_nonneg_left (Nat.cast_nonneg X) hy₀ (by linarith)
  have hmain : ((M.biUnion row).card : ℝ) ≤ K * (∑ I ∈ C, I.2) * (1 + Real.log X) +
      (17 * C.card / Real.sqrt Y) * X := calc
    _ ≤ ∑ m ∈ M, ((row m).card : ℝ) := by exact_mod_cast card_biUnion_le (s := M) (t := row)
    _ ≤ _ := sum_le_sum hrow
    _ = K * (∑ I ∈ C, I.2) * (∑ m ∈ M, (m : ℝ)⁻¹) + M.card * (C.card * (17 * Real.sqrt Y)) := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    _ ≤ K * (∑ I ∈ C, I.2) * (1 + Real.log X) + (X / (Y : ℝ)) * (C.card * (17 * Real.sqrt Y)) :=
      add_le_add (mul_le_mul_of_nonneg_left hhar (mul_nonneg hK (sum_nonneg hw)))
        (mul_le_mul_of_nonneg_right hM (by positivity))
    _ = _ := by
      congr 1
      calc
        _ = (17 * C.card * (Real.sqrt Y / Y)) * X := by ring
        _ = _ := by rw [Real.sqrt_div_self]; ring
  have hcount := (card_le_card hsub).trans ((card_union_le ..).trans
    (Nat.add_le_add_right (card_union_le ..) _))
  calc
    _ ≤ ((Nat.smoothNumbersUpTo X (Y + 1)).card : ℝ) + (largePrimeSquareInputs X Y).card +
        (M.biUnion row).card := by exact_mod_cast hcount
    _ ≤ _ := (add_le_add (add_le_add (card_smoothNumbersUpTo_le_sqrt_add_log hY hYX)
      (card_largePrimeSquareInputs_le (by omega) hYX)) hmain).trans_eq (by dsimp [K]; ring)

/-- The square root of an integer is eventually smaller than any positive
multiple of that integer. -/
theorem eventually_sqrt_le_mul {e : ℝ} (he : 0 < e) :
    ∀ᶠ X : ℕ in atTop, Real.sqrt X ≤ e * X := by
  have hlim : Tendsto (fun X : ℕ => (Real.sqrt X)⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  filter_upwards [hlim.eventually_lt_const he, eventually_gt_atTop (0 : ℕ)] with X h hX
  exact (div_le_iff₀ (Nat.cast_pos.mpr hX)).mp (Real.sqrt_div_self (x := (X : ℝ)) ▸ h.le)

/-- Choose the sieve exponent and relative radius budget before the lower
cutoff and the coefficient of the rounding error. Thus fixed-modulus errors
can be absorbed by moving the threshold in `X`. -/
theorem exists_subpolynomial_sieve_cutoff {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) :
    ∃ κ > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ L : ℕ, ∀ B : ℝ, 0 ≤ B → ∀ᶠ X : ℕ in atTop,
      ∃ Y : ℕ, L ≤ Y ∧ Y ≤ X ∧ 1 ≤ Real.log Y ∧ ∀ count radius : ℝ,
        count ≤ (X : ℝ) ^ κ → radius ≤ δ * X →
        Real.sqrt X + 8 * X * Real.log Y / Real.log X + (X : ℝ) / Y +
          (K / Real.log Y) * radius * (1 + Real.log X) +
          (B * count / Real.sqrt Y) * X ≤ ε * X := by
  let e := ε / 5
  have he : 0 < e := by dsimp [e]; positivity
  let κ := min (1 / 8 : ℝ) (e / 64)
  have hκ : 0 < κ := lt_min (by norm_num) (by positivity)
  have hκ₁ : 8 * κ ≤ 1 := by linarith only [show κ ≤ 1 / 8 from min_le_left ..]
  have hκe : 64 * κ ≤ e := by linarith only [show κ ≤ e / 64 from min_le_right ..]
  let δ := e * κ / (2 * K)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨κ, hκ, δ, hδ, ?_⟩
  intro L B hB
  -- The fourth power makes the square-root sieve remainder quadratic in Z.
  let Z (X : ℕ) := ⌈(X : ℝ) ^ κ⌉₊
  let Y (X : ℕ) := (Z X) ^ 4
  have hpow : Tendsto (fun X : ℕ => (X : ℝ) ^ κ) atTop atTop :=
    (tendsto_rpow_atTop hκ).comp tendsto_natCast_atTop_atTop
  have hZ : Tendsto Z atTop atTop := tendsto_nat_ceil_atTop.comp hpow
  have hY : Tendsto Y atTop atTop := (tendsto_pow_atTop (by decide : 4 ≠ 0)).comp hZ
  have hYr : Tendsto (fun X : ℕ => (Y X : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hY
  have hlogX : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_sqrt_le_mul he, hYr.inv_tendsto_atTop.eventually_lt_const he,
    hlogX.eventually_ge_atTop 1, (Real.tendsto_log_atTop.comp hYr).eventually_ge_atTop 1,
    hY.eventually_ge_atTop L, hpow.eventually_ge_atTop 2,
    (tendsto_natCast_atTop_atTop.comp hZ).eventually_ge_atTop (B / e),
    eventually_gt_atTop (0 : ℕ)] with X hsqrt hinv hlogX₁ hlogY₁ hYcut hpow₂ hZlarge hX
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr hX
  have hzlo : (X : ℝ) ^ κ ≤ Z X := Nat.le_ceil _
  have hz : 0 < (Z X : ℝ) := (Real.rpow_pos_of_pos hx κ).trans_le hzlo
  have hzhi : (Z X : ℝ) ≤ ((X : ℝ) ^ κ) ^ 2 := calc
    _ ≤ (X : ℝ) ^ κ + 1 := (Nat.ceil_lt_add_one (Real.rpow_nonneg hx.le κ)).le
    _ ≤ _ := by nlinarith only [hpow₂, sq_nonneg ((X : ℝ) ^ κ - 1)]
  have hlogZlo : κ * Real.log X ≤ Real.log (Z X) := by
    simpa only [Real.log_rpow hx] using Real.log_le_log (Real.rpow_pos_of_pos hx κ) hzlo
  have hlogZhi : Real.log (Z X) ≤ 2 * (κ * Real.log X) := by
    simpa only [Real.log_pow, Real.log_rpow hx, Nat.cast_ofNat] using Real.log_le_log hz hzhi
  have hlogY : Real.log (Y X) = 4 * Real.log (Z X) := by simp [Y, Real.log_pow]
  have hloglo : κ * Real.log X ≤ Real.log (Y X) := by
    linarith only [hlogY, hlogZlo, Real.log_natCast_nonneg (Z X)]
  have hloghi : Real.log (Y X) ≤ (8 * κ) * Real.log X := by linarith only [hlogY, hlogZhi]
  have hy : 0 < (Y X : ℝ) := by
    simp only [Y, Nat.cast_pow]
    exact pow_pos hz _
  have hYX : Y X ≤ X := Nat.cast_le.mp ((Real.log_le_log_iff hy hx).mp <| hloghi.trans
    (mul_le_of_le_one_left (Real.log_natCast_nonneg X) hκ₁))
  have hlogX₀ : 0 < Real.log X := zero_lt_one.trans_le hlogX₁
  have hlogY₀ : 0 < Real.log (Y X) := zero_lt_one.trans_le hlogY₁
  have hsmooth : 8 * X * Real.log (Y X) / Real.log X ≤ e * X := calc
    _ = (8 * (Real.log (Y X) / Real.log X)) * X := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by linarith only [(div_le_iff₀ hlogX₀).mpr hloghi, hκe]) hx.le
  have hsquare : (X : ℝ) / Y X ≤ e * X := by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right hinv.le hx.le
  have hlogs : (1 + Real.log X) / Real.log (Y X) ≤ 2 / κ := by
    apply (div_le_div_iff₀ hlogY₀ hκ).mpr
    nlinarith only [hloglo, mul_le_mul_of_nonneg_left hlogX₁ hκ.le]
  refine ⟨Y X, hYcut, hYX, hlogY₁, ?_⟩
  intro count radius hc hr
  have hlength : (K / Real.log (Y X)) * radius * (1 + Real.log X) ≤ e * X := calc
    _ = K * (radius * ((1 + Real.log X) / Real.log (Y X))) := by ring
    _ ≤ K * ((δ * X) * (2 / κ)) := mul_le_mul_of_nonneg_left
      (mul_le_mul hr hlogs (by positivity) (by positivity)) hK.le
    _ = _ := by dsimp [δ]; field_simp
  have hsqrtY : Real.sqrt (Y X) = (Z X : ℝ) ^ 2 := by
    rw [show (Y X : ℝ) = ((Z X : ℝ) ^ 2) ^ 2 by simp [Y, ← pow_mul],
      Real.sqrt_sq (sq_nonneg _)]
  have hround : B * count / Real.sqrt (Y X) ≤ e := by
    rw [hsqrtY]
    apply (div_le_iff₀ (sq_pos_of_pos hz)).mpr
    calc
      _ ≤ B * (Z X : ℝ) := mul_le_mul_of_nonneg_left (hc.trans hzlo) hB
      _ ≤ ((Z X : ℝ) * e) * Z X := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hZlarge) hz.le
      _ = _ := by ring
  have herror := mul_le_mul_of_nonneg_right hround hx.le
  dsimp only [e] at hsqrt hsmooth hsquare hlength herror
  linarith only [hsqrt, hsmooth, hsquare, hlength, herror]

/-- For each scale factor and error tolerance, one exponent and one radius
budget work uniformly over all interval families at sufficiently large cutoffs. -/
theorem eventually_card_aliquot_output_intervals_le_rpow {D : ℕ} (hD : 0 < D)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ κ > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ᶠ X : ℕ in atTop, ∀ C : Finset (ℝ × ℝ),
      (C.card : ℝ) ≤ (X : ℝ) ^ κ → (∀ I ∈ C, 0 ≤ I.2) → (∑ I ∈ C, I.2) ≤ δ * X →
      (((Ioc 0 X).filter fun n => X < D * s n ∧
        ∃ I ∈ C, |(s n : ℝ) - I.1| ≤ I.2).card : ℝ) ≤ ε * X := by
  obtain ⟨κ, hκ, δ, hδ, hcut⟩ := exists_subpolynomial_sieve_cutoff
    (K := 64 * (D : ℝ)) (by positivity) hε
  refine ⟨κ, hκ, δ, hδ, ?_⟩
  filter_upwards [hcut (max 2 (2 * D)) 17 (by norm_num)] with X hX
  obtain ⟨Y, hY, hYX, hlog, hb⟩ := hX
  intro C hc hw hsum
  exact (card_aliquot_output_intervals_le_sieve ((le_max_left ..).trans hY) hYX
    ((le_max_right ..).trans hY) hlog C hw).trans (hb _ _ hc hsum)

/-- Counts inside multiplicative output windows and control of both tails
give natural density zero for a preimage. -/
theorem hasDensity_zero_preimage_of_window_counts {A : Set ℕ} (f : ℕ → ℕ)
    (htail : ∀ e : ℝ, 0 < e → ∃ D : ℕ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
      (((Ioc 0 X).filter fun n => D * f n ≤ X ∨ D * X < f n).card : ℝ) ≤ e * X)
    (hwin : ∀ D : ℕ, 0 < D → ∀ e : ℝ, 0 < e → ∀ᶠ X : ℕ in atTop,
      (((Ioc 0 X).filter fun n => X < D * f n ∧ f n ≤ D * X ∧ f n ∈ A).card : ℝ) ≤ e * X) :
    (f ⁻¹' A).HasDensity 0 := by
  refine tendsto_order.2 ⟨fun z hz => .of_forall fun X => hz.trans_le (by positivity), ?_⟩
  intro ε hε
  let e := ε / 3
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨D, hD, hout⟩ := htail e he
  filter_upwards [hout, hwin D hD e he, tendsto_natCast_atTop_atTop.eventually_gt_atTop (1 / e)]
    with X houtX hhits hX
  let outside := (Ioc 0 X).filter fun n => D * f n ≤ X ∨ D * X < f n
  let hits := (Ioc 0 X).filter fun n => X < D * f n ∧ f n ≤ D * X ∧ f n ∈ A
  have hsub : (range X).filter (· ∈ f ⁻¹' A) ⊆ insert 0 (outside ∪ hits) := by
    intro n hn
    obtain ⟨hnX, hnA⟩ := mem_filter.mp hn
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact mem_insert_self ..
    have hnI := mem_Ioc.mpr ⟨hn, (mem_range.mp hnX).le⟩
    apply mem_insert_of_mem
    by_cases ho : D * f n ≤ X ∨ D * X < f n
    · exact mem_union_left _ (mem_filter.mpr ⟨hnI, ho⟩)
    push Not at ho
    exact mem_union_right _ (mem_filter.mpr ⟨hnI, ho.1, ho.2, hnA⟩)
  have hcount := (card_le_card hsub).trans ((card_insert_le ..).trans
    (Nat.add_le_add_right (card_union_le ..) 1))
  change (hits.card : ℝ) ≤ e * X at hhits
  have hzero := (div_lt_iff₀ he).mp hX
  rw [partialDensity_eq_filter, div_lt_iff₀ ((one_div_pos.mpr he).trans hX)]
  calc
    _ ≤ (outside.card : ℝ) + hits.card + 1 := by exact_mod_cast hcount
    _ < ε * X := by dsimp only [e] at houtX hhits hzero; linarith only [houtX, hhits, hzero]

private theorem preimage_of_window_counts {A : Set ℕ} (hA : HasSubpolynomialIntervalCover A)
    (f : ℕ → ℕ)
    (htail : ∀ e : ℝ, 0 < e → ∃ D : ℕ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
      (((Ioc 0 X).filter fun n => D * f n ≤ X ∨ D * X < f n).card : ℝ) ≤ e * X)
    (hwin : ∀ D : ℕ, 0 < D → ∀ e : ℝ, 0 < e →
      ∃ κ > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ᶠ X : ℕ in atTop, ∀ C : Finset (ℝ × ℝ),
        (C.card : ℝ) ≤ (X : ℝ) ^ κ → (∀ I ∈ C, 0 ≤ I.2) → (∑ I ∈ C, I.2) ≤ δ * X →
        (((Ioc 0 X).filter fun n => X < D * f n ∧
          ∃ I ∈ C, |(f n : ℝ) - I.1| ≤ I.2).card : ℝ) ≤ e * X) :
    (f ⁻¹' A).HasDensity 0 := by
  apply hasDensity_zero_preimage_of_window_counts f htail
  intro D hD e he
  obtain ⟨κ, hκ, δ, hδ, hbound⟩ := hwin D hD e he
  filter_upwards [hbound, hA D hD κ δ hκ hδ] with X hb hX
  obtain ⟨C, hc, hw, hsum, hcover⟩ := hX
  apply le_trans _ (hb C hc hw hsum)
  apply Nat.cast_le.mpr (card_le_card _)
  intro n hn
  obtain ⟨hnI, hlo, hhi, hnA⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hnI, hlo, hcover _ hnA hlo hhi⟩

/-- The aliquot preimage of a target admitting subpolynomial interval covers
has natural density zero. -/
theorem HasSubpolynomialIntervalCover.preimage_s {A : Set ℕ} (hA : HasSubpolynomialIntervalCover A) :
    (s ⁻¹' A).HasDensity 0 :=
  preimage_of_window_counts hA s (fun _ => exists_multiplier_card_aliquot_outside_le)
    (fun _ hD _ => eventually_card_aliquot_output_intervals_le_rpow hD)

/-- The identity map has arbitrarily few inputs outside a sufficiently wide
multiplicative window. -/
theorem exists_multiplier_card_id_outside_le {e : ℝ} (he : 0 < e) :
    ∃ D : ℕ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
      (((Ioc 0 X).filter fun n => D * id n ≤ X ∨ D * X < id n).card : ℝ) ≤ e * X := by
  obtain ⟨D, hD⟩ := exists_nat_gt (1 / e)
  have hDr : 0 < (D : ℝ) := (one_div_pos.mpr he).trans hD
  have hDn := Nat.cast_pos.mp hDr
  have hfrac : (1 : ℝ) / D ≤ e := (div_le_iff₀ hDr).mpr
    (by simpa only [mul_comm] using ((div_lt_iff₀ he).mp hD).le)
  refine ⟨D, hDn, .of_forall fun X => ?_⟩
  have hsub : (Ioc 0 X).filter (fun n => D * id n ≤ X ∨ D * X < id n) ⊆ Ioc 0 (X / D) := by
    intro n hn
    obtain ⟨hnI, hlo | hhi⟩ := mem_filter.mp hn
    · exact mem_Ioc.mpr ⟨(mem_Ioc.mp hnI).1, (Nat.le_div_iff_mul_le hDn).mpr
        (by simpa only [id_eq, Nat.mul_comm] using hlo)⟩
    · exact (hhi.not_ge ((mem_Ioc.mp hnI).2.trans (Nat.le_mul_of_pos_left X hDn))).elim
  calc
    _ ≤ (↑(X / D) : ℝ) := by exact_mod_cast (card_le_card hsub).trans_eq (by simp)
    _ ≤ (X : ℝ) / D := Nat.cast_div_le
    _ = (1 / (D : ℝ)) * X := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hfrac (Nat.cast_nonneg X)

/-- A target admitting subpolynomial interval covers has natural density zero.
Each interval contains at most its length plus one integers. -/
theorem HasSubpolynomialIntervalCover.hasDensity_zero {A : Set ℕ}
    (hA : HasSubpolynomialIntervalCover A) : A.HasDensity 0 := by
  apply preimage_of_window_counts hA id
  · exact fun _ => exists_multiplier_card_id_outside_le
  · intro D _ e he
    refine ⟨1 / 2, by norm_num, e / 4, by positivity, ?_⟩
    filter_upwards [eventually_sqrt_le_mul (half_pos he)] with X hX
    intro C hc hw hsum
    rw [← Real.sqrt_eq_rpow] at hc
    let row (I : ℝ × ℝ) := (Ioc 0 X).filter fun n : ℕ => |(n : ℝ) - I.1| ≤ I.2
    have hsub : (Ioc 0 X).filter (fun n => X < D * id n ∧
        ∃ I ∈ C, |(id n : ℝ) - I.1| ≤ I.2) ⊆ C.biUnion row := by
      intro n hn
      obtain ⟨hnI, _, I, hI, hhit⟩ := mem_filter.mp hn
      exact mem_biUnion.mpr ⟨I, hI, mem_filter.mpr ⟨hnI, hhit⟩⟩
    calc
      _ ≤ ∑ I ∈ C, ((row I).card : ℝ) := by
        exact_mod_cast (card_le_card hsub).trans (card_biUnion_le (s := C) (t := row))
      _ ≤ ∑ I ∈ C, (2 * I.2 + 1) := by
        apply sum_le_sum
        intro I hI
        simpa [row] using card_periodic_slope_window_le (M := 1) Nat.one_pos
          (a := fun _ => 1) (fun _ => rfl) (Ioc 0 X) I.1 (hw I hI) (c := 1) zero_lt_one
      _ = 2 * (∑ I ∈ C, I.2) + C.card := by simp [sum_add_distrib, mul_sum]
      _ ≤ _ := by linarith only [hc.trans hX, hsum]

end ErdosSwarm.Erdos955

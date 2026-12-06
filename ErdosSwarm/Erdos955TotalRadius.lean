import ErdosSwarm.Erdos955ShortIntervalCovers
import Mathlib.NumberTheory.Chebyshev

/-!
# Aliquot outputs in a finite union of intervals

For positive inputs through `X` keep outputs at least `a * X`. Their ratios
are at least `a`, so rounding the periodic gcd slope up to `a` can only
improve its approximation. After a single exceptional set is removed, the
spacing estimate on each interval costs its length divided by `a`, plus an
error independent of its center and radius. With `Y = ⌊log X / 16⌋₊`,
Chebyshev’s bound puts `lcm(1, …, Y)` below `√X`. This controls a family
of up to `c * log X` intervals, where `c` depends on the allowed error.
-/

namespace ErdosSwarm.Erdos955

open Filter Finset
open _root_.Erdos955 (s)
open scoped Classical Topology

/-- Each interval may restrict the input to a periodic set of density `d i`.
Its interval length and its rounding error are both weighted by that density.
The gcd approximation has one exceptional set for the entire family. -/
theorem card_aliquot_output_intervals_le_on_periodic {ι : Type*} (X : ℕ) {M Y : ℕ}
    (hM : 0 < M) (hY : 0 < Y) (hdvd : ∀ k, 0 < k → k ≤ Y → k ∣ M)
    {a η : ℝ} (ha : 0 < a) (hη : 0 < η) (C : Finset ι) (t w d : ι → ℝ)
    (P : ι → ℕ → Prop) (hw : ∀ i ∈ C, 0 ≤ w i)
    (hP : ∀ i ∈ C, Function.Periodic (P i) M)
    (hd : ∀ i ∈ C, {n | P i n}.HasDensity (d i)) :
    (((Ioc 0 X).filter fun n => a * X ≤ (s n : ℝ) ∧
      ∃ i ∈ C, |(s n : ℝ) - t i| ≤ w i ∧ P i n).card : ℝ) ≤
      (X : ℝ) / ((Y : ℝ) * η) + (2 / a) * (∑ i ∈ C, d i * w i) +
        (∑ i ∈ C, d i) * (η * X / a + M) := by
  let g (n : ℕ) := aliquotRatio (M.gcd n)
  let v (n : ℕ) := max a (g n)
  let b := η * X / 2
  let bad := (Ioc 0 X).filter fun n => η ≤ aliquotRatio n - g n
  let row (i : ι) := (Ioc 0 X).filter fun n =>
    P i n ∧ a ≤ v n ∧ |v n * n - (t i - b)| ≤ w i + b
  have hbad : (bad.card : ℝ) ≤ X / ((Y : ℝ) * η) :=
    card_aliquotRatio_sub_gcd_ge_le X hY hdvd hη
  have hper : Function.Periodic v M := fun n => by simp [v, g]
  have hrow (i : ι) (hi : i ∈ C) :
      ((row i).card : ℝ) ≤ (2 / a) * (d i * w i) + d i * (η * X / a + M) := calc
    _ ≤ d i * (2 * (w i + b) / a + M) :=
      card_periodic_slope_window_le_on hM hper (P i) (hP i hi) (hd i hi) _ (t i - b)
        (add_nonneg (hw i hi) (by dsimp [b]; positivity)) ha
    _ = _ := by dsimp [b]; ring
  have hsub : (Ioc 0 X).filter (fun n => a * X ≤ (s n : ℝ) ∧
      ∃ i ∈ C, |(s n : ℝ) - t i| ≤ w i ∧ P i n) ⊆ bad ∪ C.biUnion row := by
    intro n hn
    obtain ⟨hnI, hscale, i, hi, hwin, hmem⟩ := mem_filter.mp hn
    by_cases herr : η ≤ aliquotRatio n - g n
    · exact mem_union_left _ (mem_filter.mpr ⟨hnI, herr⟩)
    obtain ⟨hn0, hnX⟩ := mem_Ioc.mp hnI
    have hnr : 0 < (n : ℝ) := Nat.cast_pos.mpr hn0
    have har : a ≤ aliquotRatio n := (le_div_iff₀ hnr).mpr
      ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hnX) ha.le).trans hscale)
    have hvr : v n ≤ aliquotRatio n := max_le har (aliquotRatio_gcd_le M hn0)
    have hprod : aliquotRatio n * n = s n := div_mul_cancel₀ _ hnr.ne'
    have hupper : v n * n ≤ s n := hprod ▸ mul_le_mul_of_nonneg_right hvr hnr.le
    have hlower : (s n : ℝ) - v n * n ≤ η * X := calc
      _ = (aliquotRatio n - v n) * n := by rw [sub_mul, hprod]
      _ ≤ η * X := mul_le_mul
        ((sub_le_sub_left (le_max_right a (g n)) _).trans (lt_of_not_ge herr).le)
        (Nat.cast_le.mpr hnX) hnr.le hη.le
    apply mem_union_right
    apply mem_biUnion.mpr
    refine ⟨i, hi, mem_filter.mpr ⟨hnI, hmem, le_max_left .., abs_le.mpr ⟨?_, ?_⟩⟩⟩
    · dsimp [b]
      linarith only [(abs_le.mp hwin).1, hlower]
    · linarith only [(abs_le.mp hwin).2, hupper]
  have hunion : ((C.biUnion row).card : ℝ) ≤ ∑ I ∈ C, ((row I).card : ℝ) := by
    exact_mod_cast card_biUnion_le (s := C) (t := row)
  calc
    _ ≤ (bad.card : ℝ) + (C.biUnion row).card := by
      exact_mod_cast (card_le_card hsub).trans (card_union_le ..)
    _ ≤ (X : ℝ) / ((Y : ℝ) * η) +
        ∑ i ∈ C, ((2 / a) * (d i * w i) + d i * (η * X / a + M)) :=
      add_le_add hbad (hunion.trans (sum_le_sum hrow))
    _ = _ := by rw [sum_add_distrib, ← mul_sum, ← sum_mul, add_assoc]

/-- In a union of closed intervals, inputs with large gcd approximation error
are charged once. For each remaining interval the one-sided error adds at
most `η * X` to its length, and each residue class costs one rounding unit. -/
theorem card_aliquot_output_intervals_le_of_common_multiple (X : ℕ) {M Y : ℕ}
    (hM : 0 < M) (hY : 0 < Y) (hdvd : ∀ d, 0 < d → d ≤ Y → d ∣ M)
    {a η : ℝ} (ha : 0 < a) (hη : 0 < η) (C : Finset (ℝ × ℝ))
    (hw : ∀ I ∈ C, 0 ≤ I.2) :
    (((Ioc 0 X).filter fun n => a * X ≤ (s n : ℝ) ∧
      ∃ I ∈ C, |(s n : ℝ) - I.1| ≤ I.2).card : ℝ) ≤
      (X : ℝ) / ((Y : ℝ) * η) + (2 / a) * (∑ I ∈ C, I.2) +
        C.card * (η * X / a + M) := by
  simpa using card_aliquot_output_intervals_le_on_periodic X hM hY hdvd ha hη C
    Prod.fst Prod.snd (fun _ => 1) (fun _ _ => True) hw (fun _ _ _ => rfl)
    (fun _ _ => (Set.HasDensity.univ : (Set.univ : Set ℕ).HasDensity 1))

/-- The factorial period bound for a finite union of closed intervals. -/
theorem card_aliquot_output_intervals_le (X : ℕ) {Y : ℕ} (hY : 0 < Y)
    {a η : ℝ} (ha : 0 < a) (hη : 0 < η) (C : Finset (ℝ × ℝ))
    (hw : ∀ I ∈ C, 0 ≤ I.2) :
    (((Ioc 0 X).filter fun n => a * X ≤ (s n : ℝ) ∧
      ∃ I ∈ C, |(s n : ℝ) - I.1| ≤ I.2).card : ℝ) ≤
      (X : ℝ) / ((Y : ℝ) * η) + (2 / a) * (∑ I ∈ C, I.2) +
        C.card * (η * X / a + Y.factorial) :=
  card_aliquot_output_intervals_le_of_common_multiple X (Nat.factorial_pos Y) hY
    (fun _ hd hdY => Nat.dvd_factorial hd hdY) ha hη C hw

/-- A common multiple for all divisors through a logarithmic cutoff fits below `√X`. -/
theorem exists_lcmUpto_le_sqrt {X : ℕ} (hX : 32 ≤ Real.log X) :
    ∃ Y : ℕ, 0 < Y ∧ Real.log X ≤ 32 * Y ∧ (Nat.lcmUpto Y : ℝ) ≤ Real.sqrt X := by
  let Y := ⌊Real.log X / 16⌋₊
  have hlo : Real.log X / 16 < (Y : ℝ) + 1 := Nat.lt_floor_add_one _
  have hhi : (Y : ℝ) ≤ Real.log X / 16 := Nat.floor_le (by linarith only [hX])
  have hY : 0 < (Y : ℝ) := by linarith only [hlo, hX]
  have hXr : 0 < (X : ℝ) := zero_lt_one.trans
    ((Real.log_pos_iff (Nat.cast_nonneg X)).mp (by linarith only [hX]))
  refine ⟨Y, Nat.cast_pos.mp hY, by linarith only [hlo, hX], ?_⟩
  apply (Real.log_le_log_iff (Nat.cast_pos.mpr (Nat.lcmUpto_pos Y))
    (Real.sqrt_pos.mpr hXr)).mp
  rw [← Chebyshev.psi_eq_log_lcmUpto, Real.log_sqrt hXr.le]
  calc
    _ ≤ (Real.log 4 + 4) * Y := Chebyshev.psi_le_const_mul_self hY.le
    _ ≤ 8 * Y := mul_le_mul_of_nonneg_right
      (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]) hY.le
    _ ≤ _ := by linarith only [hhi]

/-- For `log X ≥ 32`, the approximation error, the enlargement of the
intervals and the rounding over residue classes each cost at most `e * X`. -/
theorem card_aliquot_output_intervals_le_log {X : ℕ} (hX : 32 ≤ Real.log X)
    {a e : ℝ} (ha : 0 < a) (he : 0 < e) (C : Finset (ℝ × ℝ))
    (hC : (C.card : ℝ) ≤ min (e / 2) (a * e ^ 2 / 32) * Real.log X)
    (hw : ∀ I ∈ C, 0 ≤ I.2) :
    (((Ioc 0 X).filter fun n => a * X ≤ (s n : ℝ) ∧
      ∃ I ∈ C, |(s n : ℝ) - I.1| ≤ I.2).card : ℝ) ≤
      (2 / a) * (∑ I ∈ C, I.2) + 3 * e * X := by
  obtain ⟨Y, hY, hlogY, hperiod⟩ := exists_lcmUpto_le_sqrt hX
  have hYr : 0 < (Y : ℝ) := Nat.cast_pos.mpr hY
  let η := 1 / (e * Y)
  have hη : 0 < η := one_div_pos.mpr (mul_pos he hYr)
  have hdvd (d : ℕ) (hd : 0 < d) (hdY : d ≤ Y) : d ∣ Nat.lcmUpto Y :=
    Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨hd, hdY⟩)
  have hbound := card_aliquot_output_intervals_le_of_common_multiple X
    (Nat.lcmUpto_pos Y) hY hdvd ha hη C hw
  have hbad : (X : ℝ) / (Y * η) = e * X := by dsimp [η]; field_simp
  have hblur : (C.card : ℝ) * (η * X / a) ≤ e * X := calc
    _ ≤ (a * e ^ 2 / 32 * (32 * Y)) * (η * X / a) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact hC.trans (mul_le_mul (min_le_right ..) hlogY (Real.log_natCast_nonneg X)
        (by positivity))
    _ = _ := by dsimp [η]; field_simp
  have hlogsqrt : Real.log X ≤ 2 * Real.sqrt X := by
    rw [Real.sqrt_eq_rpow]
    simpa only [div_div_eq_mul_div, div_one, mul_comm] using
      Real.log_le_rpow_div (Nat.cast_nonneg X) (by norm_num : (0 : ℝ) < 1 / 2)
  have hround : (C.card : ℝ) * Nat.lcmUpto Y ≤ e * X := calc
    _ ≤ (e / 2 * (2 * Real.sqrt X)) * Real.sqrt X := by
      apply mul_le_mul _ hperiod (Nat.cast_nonneg _) (by positivity)
      exact hC.trans (mul_le_mul (min_le_left ..) hlogsqrt (Real.log_natCast_nonneg X)
        (by positivity))
    _ = e * (Real.sqrt X * Real.sqrt X) := by ring
    _ = e * X := by rw [Real.mul_self_sqrt (Nat.cast_nonneg X)]
  rw [hbad, mul_add] at hbound
  linarith only [hbound, hblur, hround]

/-- Above the inclusive output cutoff `a * X`, the error is uniform over
families of at most `c * log X` intervals. The constant `c` is chosen
before the scale, centers and radii. -/
theorem eventually_card_aliquot_output_intervals_le_log {a ε : ℝ} (ha : 0 < a)
    (hε : 0 < ε) :
    ∃ c > (0 : ℝ), ∀ᶠ X : ℕ in atTop, ∀ C : Finset (ℝ × ℝ),
      (C.card : ℝ) ≤ c * Real.log X → (∀ I ∈ C, 0 ≤ I.2) →
      (((Ioc 0 X).filter fun n => a * X ≤ (s n : ℝ) ∧
        ∃ I ∈ C, |(s n : ℝ) - I.1| ≤ I.2).card : ℝ) ≤
        (2 / a) * (∑ I ∈ C, I.2) + ε * X := by
  let e := ε / 3
  have he : 0 < e := by dsimp [e]; positivity
  let c := min (e / 2) (a * e ^ 2 / 32)
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  refine ⟨c, hc, ?_⟩
  have hlog : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop 32] with X hX
  intro C hC hw
  convert! card_aliquot_output_intervals_le_log hX ha he C hC hw using 1
  dsimp [e]
  ring

private theorem eventually_const_le_mul_log (K : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ X : ℕ in atTop, (K : ℝ) ≤ c * Real.log X := by
  have hlog : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop ((K : ℝ) / c)] with X hX
  simpa only [mul_comm] using (div_le_iff₀ hc).mp hX

/-- Uniformly over at most `K` closed intervals, the number of positive
inputs through `X` hitting their union above the inclusive cutoff `a * X`
is at most their total length divided by `a`, up to `ε * X`. -/
theorem eventually_card_aliquot_output_intervals_le {a : ℝ} (ha : 0 < a) (K : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ C : Finset (ℝ × ℝ), C.card ≤ K → (∀ I ∈ C, 0 ≤ I.2) →
      (((Ioc 0 X).filter fun n => a * X ≤ (s n : ℝ) ∧
        ∃ I ∈ C, |(s n : ℝ) - I.1| ≤ I.2).card : ℝ) ≤
        (2 / a) * (∑ I ∈ C, I.2) + ε * X := by
  obtain ⟨c, hc, hbound⟩ := eventually_card_aliquot_output_intervals_le_log ha hε
  filter_upwards [hbound, eventually_const_le_mul_log K hc] with X hboundX hK
  exact fun C hC => hboundX C ((Nat.cast_le.mpr hC).trans hK)

/-- On the scale `(X/D, D*X]`, the target admits finite closed interval
covers of arbitrarily small total relative radius. The number of intervals
may depend on both the scale factor and the prescribed total radius. -/
def HasSmallTotalRadiusCover (A : Set ℕ) : Prop :=
  ∀ D : ℕ, 0 < D → ∀ δ : ℝ, 0 < δ → ∃ K : ℕ, ∀ᶠ X : ℕ in atTop,
    ∃ C : Finset (ℝ × ℝ), C.card ≤ K ∧ (∀ I ∈ C, 0 ≤ I.2) ∧
      (∑ I ∈ C, I.2) ≤ δ * X ∧ ∀ m ∈ A, X < D * m → m ≤ D * X →
        ∃ I ∈ C, |(m : ℝ) - I.1| ≤ I.2

/-- In each multiplicative window, covers eventually have both at most
`δ * log X` intervals and total radius at most `δ * X`, for every `δ > 0`. -/
def HasSublogIntervalCover (A : Set ℕ) : Prop :=
  ∀ D : ℕ, 0 < D → ∀ δ : ℝ, 0 < δ → ∀ᶠ X : ℕ in atTop,
    ∃ C : Finset (ℝ × ℝ), (C.card : ℝ) ≤ δ * Real.log X ∧ (∀ I ∈ C, 0 ≤ I.2) ∧
      (∑ I ∈ C, I.2) ≤ δ * X ∧ ∀ m ∈ A, X < D * m → m ≤ D * X →
        ∃ I ∈ C, |(m : ℝ) - I.1| ≤ I.2

/-- A sublogarithmic interval cover gives natural density zero for the target.
Each covering interval contains at most its length plus one integers. -/
theorem HasSublogIntervalCover.hasDensity_zero {A : Set ℕ} (hA : HasSublogIntervalCover A) :
    A.HasDensity 0 := by
  refine tendsto_order.2 ⟨fun z hz => .of_forall fun X => hz.trans_le (by positivity), ?_⟩
  intro ε hε
  let e := ε / 5
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨D, hD⟩ := exists_nat_gt (1 / e)
  have hDr : 0 < (D : ℝ) := (one_div_pos.mpr he).trans hD
  have hDn : 0 < D := Nat.cast_pos.mp hDr
  filter_upwards [hA D hDn e he, tendsto_natCast_atTop_atTop.eventually_gt_atTop
    (1 / e)] with X hCX hX
  obtain ⟨C, hcard, hw, hsum, hcover⟩ := hCX
  have hXr : 0 < (X : ℝ) := (one_div_pos.mpr he).trans hX
  have hcardX : (C.card : ℝ) ≤ e * X := hcard.trans (mul_le_mul_of_nonneg_left
    (Real.log_le_self (Nat.cast_nonneg X)) he.le)
  let row (I : ℝ × ℝ) := (range X).filter fun n : ℕ => |(n : ℝ) - I.1| ≤ I.2
  have hsub : (range X).filter (· ∈ A) ⊆ range (X / D + 1) ∪ C.biUnion row := by
    intro n hn
    obtain ⟨hnX, hnA⟩ := mem_filter.mp hn
    by_cases hsmall : D * n ≤ X
    · exact mem_union_left _ (mem_range.mpr (Nat.lt_succ_of_le
        ((Nat.le_div_iff_mul_le hDn).mpr (Nat.mul_comm D n ▸ hsmall))))
    obtain ⟨I, hI, hh⟩ := hcover n hnA (lt_of_not_ge hsmall)
      ((mem_range.mp hnX).le.trans (Nat.le_mul_of_pos_left X hDn))
    exact mem_union_right _ (mem_biUnion.mpr ⟨I, hI, mem_filter.mpr ⟨hnX, hh⟩⟩)
  have hrows : ((C.biUnion row).card : ℝ) ≤ 2 * (e * X) + e * X := calc
    _ ≤ ∑ I ∈ C, ((row I).card : ℝ) := by exact_mod_cast card_biUnion_le (s := C) (t := row)
    _ ≤ ∑ I ∈ C, (2 * I.2 + 1) := by
      apply sum_le_sum
      intro I hI
      simpa [row] using card_periodic_slope_window_le (M := 1) Nat.one_pos
        (a := fun _ => 1) (fun _ => rfl) (range X) I.1 (hw I hI) (c := 1) zero_lt_one
    _ = 2 * (∑ I ∈ C, I.2) + C.card := by simp [sum_add_distrib, mul_sum]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hsum (by norm_num)) hcardX
  have hsmall : ((X / D : ℕ) : ℝ) ≤ e * X := calc
    _ ≤ (X : ℝ) / D := Nat.cast_div_le
    _ ≤ e * X := by
      apply (div_le_iff₀ hDr).mpr
      nlinarith only [mul_le_mul_of_nonneg_right ((div_lt_iff₀ he).mp hD).le
        (Nat.cast_nonneg (α := ℝ) X)]
  have hcount := (card_le_card hsub).trans (card_union_le ..)
  rw [card_range] at hcount
  rw [partialDensity_eq_filter, div_lt_iff₀ hXr]
  calc
    _ ≤ ((X / D : ℕ) : ℝ) + 1 + (C.biUnion row).card := by exact_mod_cast hcount
    _ < ε * X := by
      have hround := (div_lt_iff₀ he).mp hX
      dsimp only [e] at hrows hsmall hround
      linarith only [hrows, hsmall, hround]

/-- A sublogarithmic cover with small total relative radius gives natural
density zero for the aliquot preimage. -/
theorem HasSublogIntervalCover.preimage_s {A : Set ℕ} (hA : HasSublogIntervalCover A) :
    (s ⁻¹' A).HasDensity 0 := by
  refine tendsto_order.2 ⟨fun z hz => .of_forall fun X => hz.trans_le (by positivity), ?_⟩
  intro ε hε
  let e := ε / 4
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨D, hD, hout⟩ := exists_multiplier_card_aliquot_outside_le he
  have hDr : 0 < (D : ℝ) := Nat.cast_pos.mpr hD
  let a := 1 / (D : ℝ)
  have ha : 0 < a := one_div_pos.mpr hDr
  obtain ⟨c, hc, hwin⟩ := eventually_card_aliquot_output_intervals_le_log ha he
  let δ := min c (e * a / 2)
  have hδ : 0 < δ := lt_min hc (by positivity)
  filter_upwards [hout, hA D hD δ hδ, hwin,
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (1 / e)] with X houtX hCX hwinX hX
  obtain ⟨C, hcard, hw, hsum, hcover⟩ := hCX
  let outside := (Ioc 0 X).filter fun n => D * s n ≤ X ∨ D * X < s n
  let hits := (Ioc 0 X).filter fun n => a * X ≤ (s n : ℝ) ∧ ∃ I ∈ C, |(s n : ℝ) - I.1| ≤ I.2
  have hsub : (range X).filter (· ∈ s ⁻¹' A) ⊆ insert 0 (outside ∪ hits) := by
    intro n hn
    obtain ⟨hnX, hnA⟩ := mem_filter.mp hn
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact mem_insert_self ..
    apply mem_insert_of_mem
    have hnI := mem_Ioc.mpr ⟨hn, (mem_range.mp hnX).le⟩
    by_cases ho : D * s n ≤ X ∨ D * X < s n
    · exact mem_union_left _ (mem_filter.mpr ⟨hnI, ho⟩)
    push Not at ho
    have hscale : a * X ≤ (s n : ℝ) := by
      rw [show a * X = (X : ℝ) / D by dsimp [a]; ring]
      apply (div_le_iff₀ hDr).mpr
      exact_mod_cast (ho.1.le.trans_eq (Nat.mul_comm D (s n)))
    exact mem_union_right _ (mem_filter.mpr ⟨hnI, hscale, hcover _ hnA ho.1 ho.2⟩)
  have hlength : (2 / a) * (∑ I ∈ C, I.2) ≤ e * X := calc
    _ ≤ (2 / a) * (δ * X) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ (2 / a) * (e * a / 2 * X) := by
      gcongr
      exact min_le_right ..
    _ = _ := by field_simp
  have hhits : (hits.card : ℝ) ≤ e * X + e * X :=
    (hwinX C (hcard.trans (mul_le_mul_of_nonneg_right (min_le_left ..)
      (Real.log_natCast_nonneg X))) hw).trans (add_le_add hlength le_rfl)
  have hcount := (card_le_card hsub).trans ((card_insert_le ..).trans
    (Nat.add_le_add_right (card_union_le ..) 1))
  rw [partialDensity_eq_filter, div_lt_iff₀ ((one_div_pos.mpr he).trans hX)]
  calc
    _ ≤ (outside.card : ℝ) + hits.card + 1 := by exact_mod_cast hcount
    _ < ε * X := by
      have hzero := (div_lt_iff₀ he).mp hX
      dsimp only [e] at houtX hhits hzero
      linarith only [houtX, hhits, hzero]

/-- Every fixed bound on the number of intervals eventually fits within
`δ * log X`, even when the bound depends on the scale factor and tolerance. -/
theorem HasSmallTotalRadiusCover.hasSublogIntervalCover {A : Set ℕ}
    (hA : HasSmallTotalRadiusCover A) : HasSublogIntervalCover A := by
  intro D hD δ hδ
  obtain ⟨K, hK⟩ := hA D hD δ hδ
  filter_upwards [hK, eventually_const_le_mul_log K hδ] with X hcov hlog
  obtain ⟨C, hC, hrest⟩ := hcov
  exact ⟨C, (Nat.cast_le.mpr hC).trans hlog, hrest⟩

/-- The fixed-cardinality total-radius criterion gives natural density zero. -/
theorem HasSmallTotalRadiusCover.hasDensity_zero {A : Set ℕ} (hA : HasSmallTotalRadiusCover A) :
    A.HasDensity 0 :=
  hA.hasSublogIntervalCover.hasDensity_zero

/-- The aliquot preimage of a target with fixed-cardinality total-radius
covers has natural density zero. -/
theorem HasSmallTotalRadiusCover.preimage_s {A : Set ℕ} (hA : HasSmallTotalRadiusCover A) :
    (s ⁻¹' A).HasDensity 0 :=
  hA.hasSublogIntervalCover.preimage_s

/-- A cover with a fixed number of centers at every relative radius gives
arbitrarily small total radius by dividing the budget among the centers. -/
theorem HasShortIntervalCover.hasSmallTotalRadiusCover {A : Set ℕ}
    (hA : HasShortIntervalCover A) : HasSmallTotalRadiusCover A := by
  intro D hD δ hδ
  obtain ⟨K, hK⟩ := hA D hD
  let η := δ / ((K : ℝ) + 1)
  have hη : 0 < η := div_pos hδ (by positivity)
  refine ⟨K, ?_⟩
  filter_upwards [hK η hη] with X hX
  obtain ⟨T, hT, hcover⟩ := hX
  let C := T.image (fun t => (t, η * X))
  have hw (I : ℝ × ℝ) (hI : I ∈ C) : I.2 = η * X := by
    obtain ⟨t, _, rfl⟩ := mem_image.mp hI
    rfl
  have hc : C.card ≤ K := card_image_le.trans hT
  refine ⟨C, hc, fun I hI => (hw I hI) ▸ mul_nonneg hη.le (Nat.cast_nonneg X), ?_, ?_⟩
  · calc
      _ = ∑ _I ∈ C, η * X := sum_congr rfl hw
      _ = (C.card : ℝ) * (η * X) := by simp
      _ ≤ ((K : ℝ) + 1) * (η * X) := mul_le_mul_of_nonneg_right
        ((Nat.cast_le.mpr hc).trans (by linarith)) (by positivity)
      _ = δ * X := by dsimp [η]; field_simp
  · intro m hm hlo hhi
    obtain ⟨t, ht, hhit⟩ := hcover m hm hlo hhi
    exact ⟨(t, η * X), mem_image_of_mem _ ht, hhit⟩

end ErdosSwarm.Erdos955

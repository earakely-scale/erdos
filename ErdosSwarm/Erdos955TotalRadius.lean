import ErdosSwarm.Erdos955ShortIntervalCovers

/-!
# Aliquot outputs in a finite union of intervals

For positive inputs through `X` keep outputs at least `a * X`. Their ratios
are at least `a`, so rounding the periodic gcd slope up to `a` can only
improve its approximation. After a single exceptional set is removed, the
spacing estimate on each interval costs its length divided by `a`, plus an
error independent of its center and radius.
-/

namespace ErdosSwarm.Erdos955

open Filter Finset
open _root_.Erdos955 (s)
open scoped Classical Topology

/-- In a union of closed intervals, inputs with large gcd approximation error
are charged once. For each remaining interval the one-sided error adds at
most `η * X` to its length, and each residue class costs one rounding unit. -/
theorem card_aliquot_output_intervals_le (X : ℕ) {Y : ℕ} (hY : 0 < Y)
    {a η : ℝ} (ha : 0 < a) (hη : 0 < η) (C : Finset (ℝ × ℝ))
    (hw : ∀ I ∈ C, 0 ≤ I.2) :
    (((Ioc 0 X).filter fun n => a * X ≤ (s n : ℝ) ∧
      ∃ I ∈ C, |(s n : ℝ) - I.1| ≤ I.2).card : ℝ) ≤
      (X : ℝ) / ((Y : ℝ) * η) + (2 / a) * (∑ I ∈ C, I.2) +
        C.card * (η * X / a + Y.factorial) := by
  let M := Y.factorial
  let g (n : ℕ) := aliquotRatio (M.gcd n)
  let v (n : ℕ) := max a (g n)
  let b := η * X / 2
  let bad := (Ioc 0 X).filter fun n => η ≤ aliquotRatio n - g n
  let row (I : ℝ × ℝ) := (Ioc 0 X).filter fun n =>
    a ≤ v n ∧ |v n * n - (I.1 - b)| ≤ I.2 + b
  have hbad : (bad.card : ℝ) ≤ X / ((Y : ℝ) * η) :=
    card_aliquotRatio_sub_gcd_ge_le X hY (fun _ hd hdY => Nat.dvd_factorial hd hdY) hη
  have hper : Function.Periodic v M := fun n => by simp [v, g]
  have hrow (I : ℝ × ℝ) (hI : I ∈ C) :
      ((row I).card : ℝ) ≤ (2 / a) * I.2 + (η * X / a + M) := calc
    _ ≤ 2 * (I.2 + b) / a + M :=
      card_periodic_slope_window_le (Nat.factorial_pos Y) hper _ (I.1 - b)
        (add_nonneg (hw I hI) (by dsimp [b]; positivity)) ha
    _ = _ := by dsimp [b]; ring
  have hsub : (Ioc 0 X).filter (fun n => a * X ≤ (s n : ℝ) ∧
      ∃ I ∈ C, |(s n : ℝ) - I.1| ≤ I.2) ⊆ bad ∪ C.biUnion row := by
    intro n hn
    obtain ⟨hnI, hscale, I, hI, hwin⟩ := mem_filter.mp hn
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
    refine ⟨I, hI, mem_filter.mpr ⟨hnI, le_max_left .., abs_le.mpr ⟨?_, ?_⟩⟩⟩
    · dsimp [b]
      linarith only [(abs_le.mp hwin).1, hlower]
    · linarith only [(abs_le.mp hwin).2, hupper]
  have hunion : ((C.biUnion row).card : ℝ) ≤ ∑ I ∈ C, ((row I).card : ℝ) := by
    exact_mod_cast card_biUnion_le (s := C) (t := row)
  calc
    _ ≤ (bad.card : ℝ) + (C.biUnion row).card := by
      exact_mod_cast (card_le_card hsub).trans (card_union_le ..)
    _ ≤ (X : ℝ) / ((Y : ℝ) * η) + ∑ I ∈ C, ((2 / a) * I.2 + (η * X / a + M)) :=
      add_le_add hbad (hunion.trans (sum_le_sum hrow))
    _ = _ := by rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, add_assoc]

/-- Uniformly over at most `K` closed intervals, the number of positive
inputs through `X` hitting their union above the inclusive cutoff `a * X`
is at most their total length divided by `a`, up to `ε * X`. -/
theorem eventually_card_aliquot_output_intervals_le {a : ℝ} (ha : 0 < a) (K : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ C : Finset (ℝ × ℝ), C.card ≤ K → (∀ I ∈ C, 0 ≤ I.2) →
      (((Ioc 0 X).filter fun n => a * X ≤ (s n : ℝ) ∧
        ∃ I ∈ C, |(s n : ℝ) - I.1| ≤ I.2).card : ℝ) ≤
        (2 / a) * (∑ I ∈ C, I.2) + ε * X := by
  let e := ε / 3
  have he : 0 < e := by dsimp [e]; positivity
  have hK : 0 < (K : ℝ) + 1 := by positivity
  let η := a * e / ((K : ℝ) + 1)
  have hη : 0 < η := div_pos (mul_pos ha he) hK
  obtain ⟨Y, hY⟩ := exists_nat_gt (1 / (e * η))
  have hYr : 0 < (Y : ℝ) := (one_div_pos.mpr (mul_pos he hη)).trans hY
  have hcoef : 1 / ((Y : ℝ) * η) ≤ e := by
    apply (div_le_iff₀ (mul_pos hYr hη)).mpr
    nlinarith only [(div_lt_iff₀ (mul_pos he hη)).mp hY]
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop
    ((K : ℝ) * Y.factorial / e)] with X hX
  intro C hC hw
  have hbad : (X : ℝ) / ((Y : ℝ) * η) ≤ e * X := calc
    _ = (1 / ((Y : ℝ) * η)) * X := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg X)
  have hblur : (K : ℝ) * (η * X / a) ≤ e * X := calc
    _ ≤ ((K : ℝ) + 1) * (η * X / a) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by dsimp [η]; field_simp
  have hround : (K : ℝ) * Y.factorial ≤ e * X := by
    simpa only [mul_comm e] using ((div_lt_iff₀ he).mp hX).le
  have herr : (C.card : ℝ) * (η * X / a + Y.factorial) ≤ e * X + e * X := calc
    _ ≤ (K : ℝ) * (η * X / a + Y.factorial) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hC) (by positivity)
    _ ≤ _ := by rw [mul_add]; exact add_le_add hblur hround
  have hcount := card_aliquot_output_intervals_le X (Nat.cast_pos.mp hYr) ha hη C hw
  dsimp only [e] at herr hbad
  linarith only [hcount, hbad, herr]

/-- On the scale `(X/D, D*X]`, the target admits finite closed interval
covers of arbitrarily small total relative radius. The number of intervals
may depend on both the scale factor and the prescribed total radius. -/
def HasSmallTotalRadiusCover (A : Set ℕ) : Prop :=
  ∀ D : ℕ, 0 < D → ∀ δ : ℝ, 0 < δ → ∃ K : ℕ, ∀ᶠ X : ℕ in atTop,
    ∃ C : Finset (ℝ × ℝ), C.card ≤ K ∧ (∀ I ∈ C, 0 ≤ I.2) ∧
      (∑ I ∈ C, I.2) ≤ δ * X ∧ ∀ m ∈ A, X < D * m → m ≤ D * X →
        ∃ I ∈ C, |(m : ℝ) - I.1| ≤ I.2

/-- The same cover condition gives natural density zero for the target.
Each covering interval contains at most its length plus one integers. -/
theorem HasSmallTotalRadiusCover.hasDensity_zero {A : Set ℕ} (hA : HasSmallTotalRadiusCover A) :
    A.HasDensity 0 := by
  refine tendsto_order.2 ⟨fun z hz => .of_forall fun X => hz.trans_le (by positivity), ?_⟩
  intro ε hε
  let e := ε / 4
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨D, hD⟩ := exists_nat_gt (1 / e)
  have hDr : 0 < (D : ℝ) := (one_div_pos.mpr he).trans hD
  have hDn : 0 < D := Nat.cast_pos.mp hDr
  obtain ⟨K, hcovers⟩ := hA D hDn e he
  filter_upwards [hcovers, tendsto_natCast_atTop_atTop.eventually_gt_atTop
    (((K : ℝ) + 1) / e)] with X hCX hX
  obtain ⟨C, hcard, hw, hsum, hcover⟩ := hCX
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
  have hrows : ((C.biUnion row).card : ℝ) ≤ 2 * (e * X) + K := calc
    _ ≤ ∑ I ∈ C, ((row I).card : ℝ) := by exact_mod_cast card_biUnion_le (s := C) (t := row)
    _ ≤ ∑ I ∈ C, (2 * I.2 + 1) := by
      apply sum_le_sum
      intro I hI
      simpa [row] using card_periodic_slope_window_le (M := 1) Nat.one_pos
        (a := fun _ => 1) (fun _ => rfl) (range X) I.1 (hw I hI) (c := 1) zero_lt_one
    _ = 2 * (∑ I ∈ C, I.2) + C.card := by simp [sum_add_distrib, mul_sum]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hsum (by norm_num)) (Nat.cast_le.mpr hcard)
  have hsmall : ((X / D : ℕ) : ℝ) ≤ e * X := calc
    _ ≤ (X : ℝ) / D := Nat.cast_div_le
    _ ≤ e * X := by
      apply (div_le_iff₀ hDr).mpr
      nlinarith only [mul_le_mul_of_nonneg_right ((div_lt_iff₀ he).mp hD).le
        (Nat.cast_nonneg (α := ℝ) X)]
  have hcount := (card_le_card hsub).trans (card_union_le ..)
  rw [card_range] at hcount
  have hXr : 0 < (X : ℝ) := (div_pos (by positivity) he).trans hX
  rw [partialDensity_eq_filter, div_lt_iff₀ hXr]
  calc
    _ ≤ ((X / D : ℕ) : ℝ) + 1 + (C.biUnion row).card := by exact_mod_cast hcount
    _ < ε * X := by
      have hround := (div_lt_iff₀ he).mp hX
      dsimp only [e] at hrows hsmall hround
      linarith only [hrows, hsmall, hround]

/-- When the scale covers have small total relative radius, the aliquot
preimage has natural density zero. -/
theorem HasSmallTotalRadiusCover.preimage_s {A : Set ℕ} (hA : HasSmallTotalRadiusCover A) :
    (s ⁻¹' A).HasDensity 0 := by
  refine tendsto_order.2 ⟨fun z hz => .of_forall fun X => hz.trans_le (by positivity), ?_⟩
  intro ε hε
  let e := ε / 4
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨D, hD, hout⟩ := exists_multiplier_card_aliquot_outside_le he
  have hDr : 0 < (D : ℝ) := Nat.cast_pos.mpr hD
  let a := 1 / (D : ℝ)
  have ha : 0 < a := one_div_pos.mpr hDr
  let δ := e * a / 2
  obtain ⟨K, hcovers⟩ := hA D hD δ (by dsimp [δ]; positivity)
  filter_upwards [hout, hcovers, eventually_card_aliquot_output_intervals_le ha K he,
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
    _ = _ := by dsimp [δ]; field_simp
  have hhits : (hits.card : ℝ) ≤ e * X + e * X :=
    (hwinX C hcard hw).trans (add_le_add hlength le_rfl)
  have hcount := (card_le_card hsub).trans ((card_insert_le ..).trans
    (Nat.add_le_add_right (card_union_le ..) 1))
  rw [partialDensity_eq_filter, div_lt_iff₀ ((one_div_pos.mpr he).trans hX)]
  calc
    _ ≤ (outside.card : ℝ) + hits.card + 1 := by exact_mod_cast hcount
    _ < ε * X := by
      have hzero := (div_lt_iff₀ he).mp hX
      dsimp only [e] at houtX hhits hzero
      linarith only [houtX, hhits, hzero]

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

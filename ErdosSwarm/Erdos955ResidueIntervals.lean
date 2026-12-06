import ErdosSwarm.Erdos955TotalRadius
import ErdosSwarm.Erdos955UniformOrbitVisits

/-!
# Aliquot sums in intervals with prescribed residues

A closed interval may specify any subset of residues modulo a fixed positive
integer. Its contribution to the count is proportional to the fraction of
residues it allows. The modulus can depend on the density tolerance and the
multiplicative window. The intervals and their residue sets can change with
the scale.
-/

namespace ErdosSwarm.Erdos955

open Filter Finset
open _root_.Erdos955 (s)
open scoped Classical Topology ArithmeticFunction.sigma

/-- A closed real interval together with its allowed residues modulo `q`. -/
structure ResidueInterval (q : ℕ) where
  center : ℝ
  radius : ℝ
  residues : Finset (ZMod q)

/-- Fraction of residue classes allowed by the interval. -/
noncomputable def ResidueInterval.weight {q : ℕ} (I : ResidueInterval q) : ℝ :=
  (I.residues.card : ℝ) / q

/-- An integer meets both the closed interval and its residue requirement. -/
def ResidueInterval.Matches {q : ℕ} (I : ResidueInterval q) (n : ℕ) : Prop :=
  |(n : ℝ) - I.center| ≤ I.radius ∧ (n : ZMod q) ∈ I.residues

private theorem residue_density {q : ℕ} (hq : 0 < q) (I : ResidueInterval q) :
    {n : ℕ | (n : ZMod q) ∈ I.residues}.HasDensity I.weight := by
  simpa [ResidueInterval.weight] using hasDensity_natCast_residues hq (I.residues : Set (ZMod q))

private theorem reflected_density {q : ℕ} (hq : 0 < q) (I : ResidueInterval q) :
    {n : ℕ | -(n : ZMod q) ∈ I.residues}.HasDensity I.weight := by
  let _ : NeZero q := ⟨hq.ne'⟩
  have hp : Function.Periodic (fun n : ℕ => (n : ZMod q) ∈ I.residues) q := fun n => by simp
  simpa using hasDensity_reflected_of_periodic hq hp (residue_density hq I)

/-- Failures of reflection modulo a fixed positive integer have density zero
in the positive input interval through `X`. -/
theorem eventually_card_reflection_exceptions_le {q : ℕ} (hq : 0 < q)
    {e : ℝ} (he : 0 < e) : ∀ᶠ X : ℕ in atTop,
      (((Ioc 0 X).filter fun n => ¬q ∣ σ 1 n).card : ℝ) ≤ e * X := by
  let E := {n : ℕ | ¬q ∣ σ 1 n}
  filter_upwards [(hasBuckDensityZero_not_dvd_sigma_one hq).uniform_intervalCount he] with X hX
  have hI : Ico 1 (1 + X) = Ioc 0 X := by
    ext n
    simp only [mem_Ico, mem_Ioc]
    omega
  simpa only [intervalCount_eq_card_filter_Ico, hI, E, Set.mem_ofPred_eq] using (hX 1).le

/-- At each fixed modulus the count is uniform over all closed intervals and
residue sets in the family. The coefficient of `log X` is chosen before the
modulus. The positive input cutoff and the lower output cutoff are inclusive. -/
theorem eventually_card_aliquot_residue_intervals_le {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∃ c > (0 : ℝ), ∀ q : ℕ, 0 < q → ∀ᶠ X : ℕ in atTop, ∀ C : Finset (ResidueInterval q),
      (∑ I ∈ C, I.weight) ≤ c * Real.log X → (∀ I ∈ C, 0 ≤ I.radius) →
      (((Ioc 0 X).filter fun n => a * X ≤ (s n : ℝ) ∧
        ∃ I ∈ C, I.Matches (s n)).card : ℝ) ≤
        (2 / a) * (∑ I ∈ C, I.weight * I.radius) + ε * X := by
  let e := ε / 4
  have he : 0 < e := by dsimp [e]; positivity
  let c := a * e ^ 2 / 32
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c, hc, ?_⟩
  intro q hq
  have hqr : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hlog : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hslow : ∀ᶠ X : ℕ in atTop, ‖Real.log (X : ℝ)‖ ≤
      e / (c * q) * ‖(X : ℝ) ^ (1 / 2 : ℝ)‖ :=
    tendsto_natCast_atTop_atTop.eventually
      ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound
        (div_pos he (mul_pos hc hqr)))
  filter_upwards [hlog.eventually_ge_atTop 32, hslow,
    eventually_card_reflection_exceptions_le hq he] with X hX hslowX hexc
  rw [Real.norm_of_nonneg (Real.log_natCast_nonneg X), Real.norm_of_nonneg (by positivity),
    ← Real.sqrt_eq_rpow] at hslowX
  intro C hC hw
  obtain ⟨Y, hY, hlogY, hperiod⟩ := exists_lcmUpto_le_sqrt hX
  let M := Nat.lcmUpto Y * q
  let η := 1 / (e * Y)
  have hYr : 0 < (Y : ℝ) := Nat.cast_pos.mpr hY
  have hη : 0 < η := one_div_pos.mpr (mul_pos he hYr)
  have hdvd (k : ℕ) (hk : 0 < k) (hkY : k ≤ Y) : k ∣ M :=
    dvd_mul_of_dvd_left (Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨hk, hkY⟩)) q
  let P (I : ResidueInterval q) (n : ℕ) := -(n : ZMod q) ∈ I.residues
  have hP (I : ResidueInterval q) : Function.Periodic (P I) M := by
    have hp : Function.Periodic (P I) q := fun n => by simp [P]
    exact hp.nat_mul _
  have hbound := card_aliquot_output_intervals_le_on_periodic X
    (Nat.mul_pos (Nat.lcmUpto_pos Y) hq) hY hdvd ha hη C
    ResidueInterval.center ResidueInterval.radius ResidueInterval.weight P hw
    (fun I _ => hP I) (fun I _ => reflected_density hq I)
  let bad := (Ioc 0 X).filter fun n => ¬q ∣ σ 1 n
  let good := (Ioc 0 X).filter fun n => a * X ≤ (s n : ℝ) ∧
    ∃ I ∈ C, |(s n : ℝ) - I.center| ≤ I.radius ∧ P I n
  have hcover : (Ioc 0 X).filter (fun n => a * X ≤ (s n : ℝ) ∧
      ∃ I ∈ C, I.Matches (s n)) ⊆ bad ∪ good := by
    intro n hn
    obtain ⟨hnI, hscale, I, hI, hwin, hmask⟩ := mem_filter.mp hn
    by_cases h : q ∣ σ 1 n
    · have hm : P I n := by
        change -(n : ZMod q) ∈ I.residues
        rwa [← s_cast_eq_neg_of_dvd_sigma_one h]
      exact mem_union_right _ (mem_filter.mpr ⟨hnI, hscale, I, hI, hwin, hm⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hnI, h⟩)
  have herr : (X : ℝ) / (Y * η) = e * X := by dsimp [η]; field_simp
  have hblur : (∑ I ∈ C, I.weight) * (η * X / a) ≤ e * X := calc
    _ ≤ (c * (32 * Y)) * (η * X / a) := mul_le_mul_of_nonneg_right
      (hC.trans (mul_le_mul_of_nonneg_left hlogY hc.le)) (by positivity)
    _ = _ := by dsimp [c, η]; field_simp
  have hround : (∑ I ∈ C, I.weight) * (M : ℝ) ≤ e * X := calc
    _ ≤ (c * (e / (c * q) * Real.sqrt X)) * (Real.sqrt X * q) := by
      apply mul_le_mul (hC.trans (mul_le_mul_of_nonneg_left hslowX hc.le)) _ (Nat.cast_nonneg M)
        (by positivity)
      simpa only [M, Nat.cast_mul] using mul_le_mul_of_nonneg_right hperiod hqr.le
    _ = e * (Real.sqrt X * Real.sqrt X) := by field_simp
    _ = _ := by rw [Real.mul_self_sqrt (Nat.cast_nonneg X)]
  have hgood : (good.card : ℝ) ≤ X / ((Y : ℝ) * η) +
      (2 / a) * (∑ I ∈ C, I.weight * I.radius) + (∑ I ∈ C, I.weight) * (η * X / a + M) := by
    convert! hbound using 1
    apply congrArg (fun S : Finset ℕ => (S.card : ℝ))
    ext n
    simp only [good, mem_filter]
  rw [herr, mul_add] at hgood
  calc
    _ ≤ (bad.card : ℝ) + good.card := by
      exact_mod_cast (card_le_card hcover).trans (card_union_le ..)
    _ ≤ _ := by
      change (bad.card : ℝ) ≤ e * X at hexc
      dsimp only [e] at hexc hgood hblur hround
      linarith only [hexc, hgood, hblur, hround]

/-- At each window size and tolerance, one fixed modulus works at all large
scales. The weighted number of intervals and their weighted total radius
have separate bounds. -/
def HasResidueIntervalCover (A : Set ℕ) : Prop :=
  ∀ D : ℕ, 0 < D → ∀ δ : ℝ, 0 < δ → ∃ q : ℕ, 0 < q ∧ ∀ᶠ X : ℕ in atTop,
    ∃ C : Finset (ResidueInterval q), (∑ I ∈ C, I.weight) ≤ δ * Real.log X ∧
      (∀ I ∈ C, 0 ≤ I.radius) ∧ (∑ I ∈ C, I.weight * I.radius) ≤ δ * X ∧
      ∀ m ∈ A, X < D * m → m ≤ D * X → ∃ I ∈ C, I.Matches m

/-- Counting integers in a masked union costs its weighted total length
plus one rounding unit for each allowed class in each interval. -/
theorem card_residue_intervals_le {q : ℕ} (hq : 0 < q) (S : Finset ℕ)
    (C : Finset (ResidueInterval q)) (hw : ∀ I ∈ C, 0 ≤ I.radius) :
    ((S.filter fun n => ∃ I ∈ C, I.Matches n).card : ℝ) ≤
      2 * (∑ I ∈ C, I.weight * I.radius) + (∑ I ∈ C, I.weight) * q := by
  let row (I : ResidueInterval q) := S.filter fun n : ℕ =>
    |(n : ℝ) - I.center| ≤ I.radius ∧ (n : ZMod q) ∈ I.residues
  have hsub : S.filter (fun n => ∃ I ∈ C, I.Matches n) ⊆ C.biUnion row := by
    intro n hn
    obtain ⟨hnS, I, hI, hh⟩ := mem_filter.mp hn
    exact mem_biUnion.mpr ⟨I, hI, mem_filter.mpr ⟨hnS, hh⟩⟩
  calc
    _ ≤ ∑ I ∈ C, ((row I).card : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans (card_biUnion_le (s := C) (t := row))
    _ ≤ ∑ I ∈ C, I.weight * (2 * I.radius + q) := by
      apply sum_le_sum
      intro I hI
      have hper : Function.Periodic (fun n : ℕ => (n : ZMod q) ∈ I.residues) q := fun n => by simp
      simpa [row, ResidueInterval.Matches, and_comm] using
        card_periodic_slope_window_le_on hq (a := fun _ => 1) (fun _ => rfl) _ hper
          (residue_density hq I) S I.center (hw I hI) (c := 1) zero_lt_one
    _ = _ := by
      rw [mul_sum, sum_mul, ← sum_add_distrib]
      apply sum_congr rfl
      intro I _
      ring

/-- A target covered by residue intervals with small weighted total radius
and sublogarithmic weighted count has natural density zero. -/
theorem HasResidueIntervalCover.hasDensity_zero {A : Set ℕ} (hA : HasResidueIntervalCover A) :
    A.HasDensity 0 := by
  refine tendsto_order.2 ⟨fun z hz => .of_forall fun X => hz.trans_le (by positivity), ?_⟩
  intro ε hε
  let e := ε / 5
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨D, hD⟩ := exists_nat_gt (1 / e)
  have hDr : 0 < (D : ℝ) := (one_div_pos.mpr he).trans hD
  have hDn := Nat.cast_pos.mp hDr
  obtain ⟨q, hq, hcov⟩ := hA D hDn e he
  have hqr : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hslow : ∀ᶠ X : ℕ in atTop, ‖Real.log (X : ℝ)‖ ≤ (1 / (q : ℝ)) * ‖(X : ℝ)‖ :=
    tendsto_natCast_atTop_atTop.eventually (Real.isLittleO_log_id_atTop.bound (one_div_pos.mpr hqr))
  filter_upwards [hcov, hslow, tendsto_natCast_atTop_atTop.eventually_gt_atTop (1 / e)]
    with X hCX hslowX hX
  obtain ⟨C, hc, hw, hsum, hcover⟩ := hCX
  rw [Real.norm_of_nonneg (Real.log_natCast_nonneg X), Real.norm_of_nonneg (Nat.cast_nonneg X)]
    at hslowX
  have hround : (∑ I ∈ C, I.weight) * q ≤ e * X := calc
    _ ≤ (e * (1 / (q : ℝ) * X)) * q := mul_le_mul_of_nonneg_right
      (hc.trans (mul_le_mul_of_nonneg_left hslowX he.le)) hqr.le
    _ = _ := by field_simp
  let hits := (range X).filter fun n => ∃ I ∈ C, I.Matches n
  have hsub : (range X).filter (· ∈ A) ⊆ range (X / D + 1) ∪ hits := by
    intro n hn
    obtain ⟨hnX, hnA⟩ := mem_filter.mp hn
    by_cases hsmall : D * n ≤ X
    · exact mem_union_left _ (mem_range.mpr (Nat.lt_succ_of_le
        ((Nat.le_div_iff_mul_le hDn).mpr (Nat.mul_comm D n ▸ hsmall))))
    exact mem_union_right _ (mem_filter.mpr ⟨hnX, hcover n hnA (lt_of_not_ge hsmall)
      ((mem_range.mp hnX).le.trans (Nat.le_mul_of_pos_left X hDn))⟩)
  have hhits : (hits.card : ℝ) ≤ 2 * (e * X) + e * X :=
    (card_residue_intervals_le hq (range X) C hw).trans
      (add_le_add (mul_le_mul_of_nonneg_left hsum (by norm_num)) hround)
  have hsmall : ((X / D : ℕ) : ℝ) ≤ e * X := calc
    _ ≤ (X : ℝ) / D := Nat.cast_div_le
    _ ≤ e * X := by
      apply (div_le_iff₀ hDr).mpr
      nlinarith only [mul_le_mul_of_nonneg_right ((div_lt_iff₀ he).mp hD).le
        (Nat.cast_nonneg (α := ℝ) X)]
  have hcount := (card_le_card hsub).trans (card_union_le ..)
  rw [card_range] at hcount
  rw [partialDensity_eq_filter, div_lt_iff₀ ((one_div_pos.mpr he).trans hX)]
  calc
    _ ≤ ((X / D : ℕ) : ℝ) + 1 + hits.card := by exact_mod_cast hcount
    _ < ε * X := by
      have hone := (div_lt_iff₀ he).mp hX
      dsimp only [e] at hsmall hhits hone
      linarith only [hsmall, hhits, hone]

/-- The aliquot preimage of any target with a residue-interval cover has
natural density zero. This proves the corresponding special case of #955. -/
theorem HasResidueIntervalCover.preimage_s {A : Set ℕ} (hA : HasResidueIntervalCover A) :
    (s ⁻¹' A).HasDensity 0 := by
  refine tendsto_order.2 ⟨fun z hz => .of_forall fun X => hz.trans_le (by positivity), ?_⟩
  intro ε hε
  let e := ε / 4
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨D, hD, hout⟩ := exists_multiplier_card_aliquot_outside_le he
  have hDr : 0 < (D : ℝ) := Nat.cast_pos.mpr hD
  let a := 1 / (D : ℝ)
  have ha : 0 < a := one_div_pos.mpr hDr
  obtain ⟨c, hc, hwin⟩ := eventually_card_aliquot_residue_intervals_le ha he
  let δ := min c (e * a / 2)
  have hδ : 0 < δ := lt_min hc (by positivity)
  obtain ⟨q, hq, hcov⟩ := hA D hD δ hδ
  filter_upwards [hout, hcov, hwin q hq, tendsto_natCast_atTop_atTop.eventually_gt_atTop (1 / e)]
    with X houtX hCX hwinX hX
  obtain ⟨C, hcard, hw, hsum, hcover⟩ := hCX
  let outside := (Ioc 0 X).filter fun n => D * s n ≤ X ∨ D * X < s n
  let hits := (Ioc 0 X).filter fun n => a * X ≤ (s n : ℝ) ∧ ∃ I ∈ C, I.Matches (s n)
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
  have hlength : (2 / a) * (∑ I ∈ C, I.weight * I.radius) ≤ e * X := calc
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

/-- Lift any finite interval cover to the full mask modulo one, preserving
the count, the radius budget, and all covered points. -/
theorem exists_residue_cover_mod_one {A : Set ℕ} {D X : ℕ} {k w : ℝ}
    {C : Finset (ℝ × ℝ)} (hc : (C.card : ℝ) ≤ k) (hw : ∀ I ∈ C, 0 ≤ I.2)
    (hsum : (∑ I ∈ C, I.2) ≤ w) (hcover : ∀ n ∈ A, X < D * n → n ≤ D * X →
      ∃ I ∈ C, |(n : ℝ) - I.1| ≤ I.2) :
    ∃ F : Finset (ResidueInterval 1), (∑ I ∈ F, I.weight) ≤ k ∧
      (∀ I ∈ F, 0 ≤ I.radius) ∧ (∑ I ∈ F, I.weight * I.radius) ≤ w ∧
      ∀ n ∈ A, X < D * n → n ≤ D * X → ∃ I ∈ F, I.Matches n := by
  let f : (ℝ × ℝ) ↪ ResidueInterval 1 :=
    ⟨fun I => ⟨I.1, I.2, univ⟩, fun I J h =>
      Prod.ext (congrArg ResidueInterval.center h) (congrArg ResidueInterval.radius h)⟩
  have hrad (I : ℝ × ℝ) : (f I).radius = I.2 := rfl
  have hwt (I : ℝ × ℝ) : (f I).weight = 1 := by simp [f, ResidueInterval.weight]
  refine ⟨C.map f, ?_, ?_, ?_, ?_⟩
  · simpa only [sum_map, hwt, sum_const, nsmul_eq_mul, mul_one] using hc
  · intro J hJ
    obtain ⟨I, hI, rfl⟩ := mem_map.mp hJ
    exact hw I hI
  · simpa only [sum_map, hwt, one_mul, hrad] using hsum
  · intro n hn hlo hhi
    obtain ⟨I, hI, hhit⟩ := hcover n hn hlo hhi
    exact ⟨f I, mem_map.mpr ⟨I, hI, rfl⟩, hhit, mem_univ _⟩

/-- The full residue set modulo one has weight one, giving every
sublogarithmic interval cover a residue-interval cover. -/
theorem HasSublogIntervalCover.hasResidueIntervalCover {A : Set ℕ} (hA : HasSublogIntervalCover A) :
    HasResidueIntervalCover A := by
  intro D hD δ hδ
  refine ⟨1, Nat.one_pos, ?_⟩
  filter_upwards [hA D hD δ hδ] with X hX
  obtain ⟨C, hc, hw, hsum, hcover⟩ := hX
  exact exists_residue_cover_mod_one hc hw hsum hcover

end ErdosSwarm.Erdos955

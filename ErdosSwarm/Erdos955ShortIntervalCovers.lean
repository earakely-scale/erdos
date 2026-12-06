import ErdosSwarm.Erdos955OutputIntervals
import ErdosSwarm.Erdos955UniformIntervals
import ErdosSwarm.Erdos955UpperBuckDensity

/-!
# Short interval covers of targets for Erdős problem 955

Suppose the part of a target in `(X/D, D*X]` can be covered by a bounded
number of closed intervals of arbitrarily small relative radius. The two
output tails of the aliquot sum have small mass for a suitable `D`. Within
the cutoff, the uniform short-interval estimate applies to every center.

The dyadic blocks starting at `2^j` and ending at `2^j + 2^j / (j+1)`
satisfy this condition. They also contain arbitrarily long intervals, so
every periodic cover has density one.
-/

namespace ErdosSwarm.Erdos955

open Filter Finset
open _root_.Erdos955 (s)
open scoped Classical Topology

/-- In each multiplicative window `(X/D, D*X]`, at most `K(D)` closed
intervals of radius `η*X` cover the target for all sufficiently large `X`.
The centers may depend on `D`, `η`, and `X`. -/
def HasShortIntervalCover (A : Set ℕ) : Prop :=
  ∀ D : ℕ, 0 < D → ∃ K : ℕ, ∀ η : ℝ, 0 < η → ∀ᶠ X : ℕ in atTop,
    ∃ C : Finset ℝ, C.card ≤ K ∧ ∀ a ∈ A, X < D * a → a ≤ D * X →
      ∃ t ∈ C, |(a : ℝ) - t| ≤ η * X

private theorem hasDensity_zero_preimage_of_window_bounds {A : Set ℕ}
    (hA : HasShortIntervalCover A) (f : ℕ → ℕ)
    (htail : ∀ ε : ℝ, 0 < ε → ∃ D : ℕ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
      (((Ioc 0 X).filter fun n => D * f n ≤ X ∨ D * X < f n).card : ℝ) ≤ ε * X)
    (hwindow : ∀ ε : ℝ, 0 < ε → ∃ δ > (0 : ℝ), ∀ᶠ X : ℕ in atTop, ∀ t : ℝ,
      (((Ioc 0 X).filter fun n => |(f n : ℝ) - t| ≤ δ * X).card : ℝ) < ε * X) :
    (f ⁻¹' A).HasDensity 0 := by
  refine tendsto_order.2 ⟨fun a ha => .of_forall (fun X => ha.trans_le (by positivity)), ?_⟩
  intro ε hε
  let e := ε / 3
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨D, hD, hout⟩ := htail e he
  obtain ⟨K, hcover⟩ := hA D hD
  have hK : 0 < (K : ℝ) + 1 := by positivity
  let b := e / ((K : ℝ) + 1)
  have hb : 0 < b := div_pos he hK
  obtain ⟨δ, hδ, hwin⟩ := hwindow b hb
  filter_upwards [hout, hcover δ hδ, hwin,
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (1 / e)] with X houtX hCX hwinX hX
  obtain ⟨C, hcard, hC⟩ := hCX
  let outside := (Ioc 0 X).filter fun n => D * f n ≤ X ∨ D * X < f n
  let B (t : ℝ) := (Ioc 0 X).filter fun n => |(f n : ℝ) - t| ≤ δ * X
  have hsub : (range X).filter (· ∈ f ⁻¹' A) ⊆ insert 0 (outside ∪ C.biUnion B) := by
    intro n hn
    obtain ⟨hnX, hnA⟩ := mem_filter.mp hn
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact mem_insert_self ..
    apply mem_insert_of_mem
    have hnI := mem_Ioc.mpr ⟨hn, (mem_range.mp hnX).le⟩
    by_cases ho : D * f n ≤ X ∨ D * X < f n
    · exact mem_union_left _ (mem_filter.mpr ⟨hnI, ho⟩)
    push Not at ho
    obtain ⟨t, ht, hhit⟩ := hC (f n) hnA ho.1 ho.2
    exact mem_union_right _ (mem_biUnion.mpr ⟨t, ht, mem_filter.mpr ⟨hnI, hhit⟩⟩)
  have hmass : ((C.biUnion B).card : ℝ) ≤ e * X := calc
    _ ≤ ∑ t ∈ C, ((B t).card : ℝ) := by exact_mod_cast card_biUnion_le (s := C) (t := B)
    _ ≤ ∑ _t ∈ C, b * X := sum_le_sum fun t _ => (hwinX t).le
    _ = (C.card : ℝ) * (b * X) := by simp
    _ ≤ ((K : ℝ) + 1) * (b * X) :=
      mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hcard).trans (by linarith)) (by positivity)
    _ = e * X := by dsimp [b]; field_simp
  have hcount := (card_le_card hsub).trans ((card_insert_le ..).trans
    (Nat.add_le_add_right (card_union_le ..) 1))
  rw [partialDensity_eq_filter, div_lt_iff₀ ((one_div_pos.mpr he).trans hX)]
  have hzero := (div_lt_iff₀ he).mp hX
  calc
    _ ≤ (outside.card : ℝ) + (C.biUnion B).card + 1 := by exact_mod_cast hcount
    _ < ε * X := by dsimp only [e] at houtX hmass hzero; linarith only [houtX, hmass, hzero]

/-- The aliquot preimage of a target with short interval covers on each
multiplicative scale has natural density zero. -/
theorem HasShortIntervalCover.preimage_s {A : Set ℕ} (hA : HasShortIntervalCover A) :
    (s ⁻¹' A).HasDensity 0 :=
  hasDensity_zero_preimage_of_window_bounds hA s
    (fun _ => exists_multiplier_card_aliquot_outside_le)
    (fun _ => exists_radius_card_aliquot_output_window_lt)

/-- The same covers imply natural density zero for the target itself. -/
theorem HasShortIntervalCover.hasDensity_zero {A : Set ℕ} (hA : HasShortIntervalCover A) :
    A.HasDensity 0 := by
  apply hasDensity_zero_preimage_of_window_bounds hA id
  · intro ε hε
    obtain ⟨D, hD⟩ := exists_nat_gt (1 / ε)
    have hDr := (one_div_pos.mpr hε).trans hD
    have hDn : 0 < D := Nat.cast_pos.mp hDr
    refine ⟨D, hDn, .of_forall fun X => ?_⟩
    have hsub : (Ioc 0 X).filter (fun n => D * id n ≤ X ∨ D * X < id n) ⊆ Ioc 0 (X / D) := by
      intro n hn
      obtain ⟨hnI, hsmall | hlarge⟩ := mem_filter.mp hn
      · exact mem_Ioc.mpr ⟨(mem_Ioc.mp hnI).1, (Nat.le_div_iff_mul_le hDn).mpr
          (by simpa only [id_eq, Nat.mul_comm] using hsmall)⟩
      · exact (hlarge.not_ge ((mem_Ioc.mp hnI).2.trans (Nat.le_mul_of_pos_left X hDn))).elim
    calc
      _ ≤ (↑(X / D : ℕ) : ℝ) := by
        exact_mod_cast (card_le_card hsub).trans_eq (by rw [Nat.card_Ioc, Nat.sub_zero])
      _ ≤ (X : ℝ) / D := Nat.cast_div_le
      _ ≤ ε * X := by
        apply (div_le_iff₀ hDr).mpr
        nlinarith only [mul_le_mul_of_nonneg_right ((div_lt_iff₀ hε).mp hD).le
          (Nat.cast_nonneg (α := ℝ) X)]
  · intro ε hε
    refine ⟨ε / 4, by positivity, ?_⟩
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (2 / ε)] with X hX
    intro t
    have h := card_periodic_slope_window_le (M := 1) Nat.one_pos (a := fun _ => 1)
      (fun _ => rfl) (Ioc 0 X) t (w := ε / 4 * X) (by positivity) (c := 1) zero_lt_one
    simp only [le_refl, true_and, one_mul, div_one, Nat.cast_one] at h
    change (((Ioc 0 X).filter fun n : ℕ => |(n : ℝ) - t| ≤ ε / 4 * X).card : ℝ) < ε * X
    linarith only [h, (div_lt_iff₀ hε).mp hX]

/-- The union, over `j ≥ 1`, of the closed integer blocks with left endpoint
`2^j` and width `⌊2^j/(j+1)⌋`. The division inside the endpoint is natural division. -/
def dyadicBlocks : Set ℕ :=
  {a | ∃ j : ℕ, 1 ≤ j ∧ 2 ^ j ≤ a ∧ a ≤ 2 ^ j + 2 ^ j / (j + 1)}

/-- At scale `D` it suffices to use the last `1 + floor(log₂(2D²))` powers
of two up to `D*X` as centers. The intersecting block indices tend to
infinity uniformly, so their widths are eventually at most `η*X`. -/
theorem hasShortIntervalCover_dyadicBlocks : HasShortIntervalCover dyadicBlocks := by
  intro D hD
  let K := Nat.log 2 (2 * D ^ 2) + 1
  refine ⟨K, fun η hη => ?_⟩
  obtain ⟨J, hJ⟩ := exists_nat_gt ((D : ℝ) / η)
  filter_upwards [eventually_ge_atTop (2 * D * 2 ^ J), eventually_gt_atTop (0 : ℕ)]
    with X hlarge hX
  let m := Nat.log 2 (D * X)
  let center (i : ℕ) : ℝ := (2 ^ (m - i) : ℕ)
  refine ⟨(range K).image center, card_image_le.trans (card_range K).le, ?_⟩
  rintro a ⟨j, _, hleft, hright⟩ hlo hhi
  have htop : 2 ^ j ≤ D * X := hleft.trans hhi
  have hnear : X < 2 * D * 2 ^ j := calc
    X < D * a := hlo
    _ ≤ D * (2 ^ j + 2 ^ j) := Nat.mul_le_mul_left D
      (hright.trans (Nat.add_le_add_left (Nat.div_le_self ..) _))
    _ = 2 * D * 2 ^ j := by ring
  have hjm : j ≤ m := Nat.le_log_of_pow_le (by decide) htop
  have hratio : 2 ^ (m - j) < 2 * D ^ 2 := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2 ^ j)
    calc
      2 ^ j * 2 ^ (m - j) = 2 ^ m := by rw [← pow_add, Nat.add_sub_of_le hjm]
      _ ≤ D * X := Nat.pow_log_le_self 2 (Nat.mul_ne_zero hD.ne' hX.ne')
      _ < D * (2 * D * 2 ^ j) := Nat.mul_lt_mul_of_pos_left hnear hD
      _ = 2 ^ j * (2 * D ^ 2) := by ring
  have hi : m - j < K := Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) hratio.le)
  refine ⟨((2 ^ j : ℕ) : ℝ), mem_image.mpr ⟨m - j, mem_range.mpr hi, ?_⟩, ?_⟩
  · dsimp [center]
    rw [show m - (m - j) = j by omega]
  · have hJj : J < j := by
      by_contra! h
      exact hnear.not_ge ((Nat.mul_le_mul_left (2 * D) (Nat.pow_le_pow_right (by decide) h)).trans
        hlarge)
    have hscale : (D : ℝ) ≤ η * (j + 1 : ℝ) := calc
      _ ≤ (J : ℝ) * η := ((div_lt_iff₀ hη).mp hJ).le
      _ ≤ (j + 1 : ℝ) * η := mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show J ≤ j + 1 by omega)) hη.le
      _ = _ := mul_comm ..
    have hwidth : ((2 ^ j / (j + 1) : ℕ) : ℝ) ≤ η * X := by
      apply le_of_mul_le_mul_right (a := (j : ℝ) + 1) _ (by positivity)
      calc
        _ ≤ ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast Nat.div_mul_le_self (2 ^ j) (j + 1)
        _ ≤ (D : ℝ) * X := by exact_mod_cast htop
        _ ≤ η * X * (j + 1 : ℝ) := by
          rw [mul_right_comm η]
          exact mul_le_mul_of_nonneg_right hscale (Nat.cast_nonneg X)
    have hright' : (a : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) + ((2 ^ j / (j + 1) : ℕ) : ℝ) := by
      exact_mod_cast hright
    rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hleft))]
    linarith only [hright', hwidth]

/-- The dyadic blocks have natural density zero. -/
theorem hasDensity_zero_dyadicBlocks : dyadicBlocks.HasDensity 0 :=
  hasShortIntervalCover_dyadicBlocks.hasDensity_zero

/-- Positive inputs whose aliquot sum hits the dyadic blocks have density zero. -/
theorem hasDensity_zero_preimage_dyadicBlocks : (s ⁻¹' dyadicBlocks).HasDensity 0 :=
  hasShortIntervalCover_dyadicBlocks.preimage_s

/-- At the inclusive endpoint of block `j`, the target already contains
at least `2^j/(j+1)` positive integers, with the lower bound taken in ℝ. -/
theorem le_card_dyadicBlocks_at_endpoint {j : ℕ} (hj : 1 ≤ j) :
    (2 : ℝ) ^ j / (j + 1 : ℝ) ≤
      (((Ioc 0 (2 ^ j + 2 ^ j / (j + 1))).filter (· ∈ dyadicBlocks)).card : ℝ) := by
  let b : ℕ := 2 ^ j
  let w := b / (j + 1)
  have hsub : Icc b (b + w) ⊆ (Ioc 0 (b + w)).filter (· ∈ dyadicBlocks) := by
    intro a ha
    obtain ⟨hl, hr⟩ := mem_Icc.mp ha
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(pow_pos (by decide : 0 < 2) j).trans_le hl, hr⟩,
      ⟨j, hj, hl, hr⟩⟩
  have hcard : w + 1 ≤ ((Ioc 0 (b + w)).filter (· ∈ dyadicBlocks)).card := calc
    w + 1 = (Icc b (b + w)).card := by simp [Nat.card_Icc, Nat.add_assoc]
    _ ≤ _ := card_le_card hsub
  have hfloor : b < (w + 1) * (j + 1) :=
    (Nat.div_lt_iff_lt_mul (Nat.succ_pos j)).mp (Nat.lt_succ_self w)
  calc
    _ ≤ ((w + 1 : ℕ) : ℝ) := by
      apply (div_le_iff₀ (by positivity)).mpr
      exact_mod_cast hfloor.le
    _ ≤ _ := Nat.cast_le.mpr hcard

/-- The block of index `2*L+1` contains an interval of length `L`. -/
theorem exists_Ico_subset_dyadicBlocks (L : ℕ) :
    ∃ u : ℕ, Set.Ico u (u + L) ⊆ dyadicBlocks := by
  let j := L + L + 1
  have hw : L ≤ 2 ^ j / (j + 1) := (Nat.le_div_iff_mul_le (Nat.succ_pos j)).mpr <| calc
    L * (j + 1) = 2 * (L * (L + 1)) := by dsimp [j]; ring
    _ ≤ 2 * (2 ^ L * 2 ^ L) := Nat.mul_le_mul_left 2
      (Nat.mul_le_mul L.lt_two_pow_self.le L.lt_two_pow_self)
    _ = 2 ^ j := by simp [j, pow_add, mul_comm]
  refine ⟨2 ^ j, fun a ha => ⟨j, by dsimp [j]; omega, ha.1, ?_⟩⟩
  exact ha.2.le.trans (Nat.add_le_add_left hw _)

/-- A set containing an interval of every finite length has upper Buck density
one, since a full period inside the set saturates every periodic cover. -/
theorem upperBuckDensity_eq_one_of_long_intervals {A : Set ℕ}
    (hA : ∀ L : ℕ, ∃ u : ℕ, Set.Ico u (u + L) ⊆ A) : upperBuckDensity A = 1 := by
  refine le_antisymm (upperBuckDensity_le_one A) (le_of_not_gt fun h => ?_)
  obtain ⟨d, ⟨m, P, hm, hp, hAP, hd⟩, hdlt⟩ := upperBuckDensity_lt_iff.mp h
  obtain ⟨u, hu⟩ := hA m
  have hc : intervalCount P u m = m := Nat.count_of_forall fun i hi =>
    hAP (hu ⟨Nat.le_add_right .., Nat.add_lt_add_left hi u⟩)
  have herr : |(m : ℝ) - m * d| ≤ 0 := by
    simpa only [hc, Nat.mod_self, Nat.cast_zero] using
      abs_intervalCount_sub_mul_density_le_mod hm hp hd u m
  linarith only [(abs_le.mp herr).2, mul_lt_mul_of_pos_left hdlt (Nat.cast_pos.mpr hm : (0 : ℝ) < m)]

/-- The dyadic blocks have upper Buck density one. -/
theorem upperBuckDensity_dyadicBlocks : upperBuckDensity dyadicBlocks = 1 :=
  upperBuckDensity_eq_one_of_long_intervals exists_Ico_subset_dyadicBlocks

end ErdosSwarm.Erdos955

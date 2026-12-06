import ErdosSwarm.Erdos955TotalRadius

/-!
# Spaced blocks separating two interval-cover criteria for Erdős problem 955

At scale `B = j * 2^(j²)`, place `j` equally spaced blocks of length
`⌊2^(j²)/j⌋`. For a fixed multiplicative window, eventually only one
layer can meet the window. Its block count is sublogarithmic and its total
length is small relative to the scale. Conversely, its left endpoints
force a lower bound on the number of intervals for a fixed radius budget.
-/

namespace ErdosSwarm.Erdos955

open Filter Finset
open _root_.Erdos955 (s)
open scoped Classical

/-- The distance between consecutive left endpoints in layer `j`. -/
def spacedBlockStep (j : ℕ) : ℕ := 2 ^ (j ^ 2)

/-- The first left endpoint of layer `j`. -/
def spacedBlockBase (j : ℕ) : ℕ := j * spacedBlockStep j

/-- The number of integers in each half-open block of layer `j`. -/
def spacedBlockLength (j : ℕ) : ℕ := spacedBlockStep j / j

def spacedBlockStart (j i : ℕ) : ℕ := spacedBlockBase j + i * spacedBlockStep j

/-- The `j` half-open blocks with left endpoints in arithmetic progression. -/
def spacedBlockLayer (j : ℕ) : Finset ℕ :=
  (range j).biUnion fun i => Ico (spacedBlockStart j i) (spacedBlockStart j i + spacedBlockLength j)

/-- The union of the layers of positive index. -/
def spacedBlockLayers : Set ℕ := {n | ∃ j : ℕ, 0 < j ∧ n ∈ spacedBlockLayer j}

theorem mem_spacedBlockLayer {j n : ℕ} : n ∈ spacedBlockLayer j ↔
    ∃ i < j, spacedBlockStart j i ≤ n ∧ n < spacedBlockStart j i + spacedBlockLength j := by
  simp [spacedBlockLayer]

private theorem step_pos (j : ℕ) : 0 < spacedBlockStep j := pow_pos (by decide) _

private theorem base_mono : Monotone spacedBlockBase := by
  intro j k hjk
  exact Nat.mul_le_mul hjk (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left hjk 2))

private theorem base_growth (j : ℕ) :
    (j + 1) * spacedBlockBase j ≤ spacedBlockBase (j + 1) := by
  have hstep : j * spacedBlockStep j ≤ spacedBlockStep (j + 1) := calc
    _ ≤ 2 ^ (2 * j + 1) * 2 ^ (j ^ 2) := Nat.mul_le_mul_right _ <|
      j.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
    _ = _ := by rw [← pow_add]; congr 1; ring
  exact Nat.mul_le_mul_left (j + 1) hstep

private theorem layer_bounds {j n : ℕ} (hn : n ∈ spacedBlockLayer j) :
    spacedBlockBase j ≤ n ∧ n < 2 * spacedBlockBase j := by
  obtain ⟨i, hi, hlo, hhi⟩ := mem_spacedBlockLayer.mp hn
  have hend : (i + 1) * spacedBlockStep j ≤ spacedBlockBase j :=
    Nat.mul_le_mul_right _ hi.succ_le
  rw [Nat.succ_mul] at hend
  have hlen : spacedBlockLength j ≤ spacedBlockStep j := Nat.div_le_self ..
  unfold spacedBlockStart at hlo hhi
  omega

/-- The interval from one layer base up to the next contains only that layer. -/
theorem mem_spacedBlockLayers_iff {j n : ℕ} (hj : 0 < j)
    (hl : spacedBlockBase j ≤ n) (hr : n < spacedBlockBase (j + 1)) :
    n ∈ spacedBlockLayers ↔ n ∈ spacedBlockLayer j := by
  refine ⟨?_, fun hn => ⟨j, hj, hn⟩⟩
  rintro ⟨k, hk, hn⟩
  obtain ⟨hlo, hhi⟩ := layer_bounds hn
  rcases lt_trichotomy k j with h | rfl | h
  · have hnext := (Nat.mul_le_mul_right (spacedBlockBase k) (show 2 ≤ k + 1 by omega)).trans
      ((base_growth k).trans (base_mono h.succ_le))
    omega
  · exact hn
  · exact (hr.not_ge ((base_mono h.succ_le).trans hlo)).elim

private theorem sq_le_step (j : ℕ) : j ^ 2 ≤ spacedBlockStep j := (j ^ 2).lt_two_pow_self.le

/-- The first blocks alone contain consecutive intervals of every finite length. -/
theorem exists_Ico_subset_spacedBlockLayers (L : ℕ) :
    ∃ u : ℕ, Set.Ico u (u + L) ⊆ spacedBlockLayers := by
  let j := L + 1
  have hlen : L ≤ spacedBlockLength j := (Nat.le_div_iff_mul_le (Nat.succ_pos L)).mpr <| calc
    L * j ≤ j * j := Nat.mul_le_mul_right _ (Nat.le_succ L)
    _ ≤ spacedBlockStep j := by simpa [sq] using sq_le_step j
  refine ⟨spacedBlockBase j, fun n hn => ⟨j, Nat.succ_pos L, mem_spacedBlockLayer.mpr
    ⟨0, Nat.succ_pos L, ?_, ?_⟩⟩⟩
  · simpa [spacedBlockStart] using hn.1
  · simpa [spacedBlockStart] using hn.2.trans_le (Nat.add_le_add_left hlen (spacedBlockBase j))

theorem upperBuckDensity_spacedBlockLayers : upperBuckDensity spacedBlockLayers = 1 :=
  upperBuckDensity_eq_one_of_long_intervals exists_Ico_subset_spacedBlockLayers

/-- Close up each half-open block to a real interval. The sum of their
radii is at most half the spacing, including the rounding in the lengths. -/
private theorem cover_layer (j : ℕ) :
    ∃ C : Finset (ℝ × ℝ), C.card ≤ j ∧ (∀ I ∈ C, 0 ≤ I.2) ∧
      (∑ I ∈ C, I.2) ≤ (spacedBlockStep j : ℝ) / 2 ∧
      ∀ n ∈ spacedBlockLayer j, ∃ I ∈ C, |(n : ℝ) - I.1| ≤ I.2 := by
  let w := (spacedBlockLength j : ℝ) / 2
  let interval (i : ℕ) : ℝ × ℝ := (spacedBlockStart j i + w, w)
  let C := (range j).image interval
  have hc : C.card ≤ j := card_image_le.trans (card_range j).le
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hr (I : ℝ × ℝ) (hI : I ∈ C) : I.2 = w := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hI
    rfl
  refine ⟨C, hc, fun I hI => (hr I hI) ▸ hw, ?_, ?_⟩
  · calc
      (∑ I ∈ C, I.2) = ∑ _I ∈ C, w := sum_congr rfl hr
      _ = C.card * w := by simp
      _ ≤ (j : ℝ) * w := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hw
      _ = ((spacedBlockLength j : ℝ) * j) / 2 := by dsimp [w]; ring
      _ ≤ (spacedBlockStep j : ℝ) / 2 :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.div_mul_le_self (spacedBlockStep j) j)
          (by norm_num)
  · intro n hn
    obtain ⟨i, hi, hl, hh⟩ := mem_spacedBlockLayer.mp hn
    refine ⟨interval i, mem_image_of_mem _ (mem_range.mpr hi), ?_⟩
    have hl' : (spacedBlockStart j i : ℝ) ≤ n := by exact_mod_cast hl
    have hh' : (n : ℝ) < spacedBlockStart j i + (spacedBlockLength j : ℝ) := by exact_mod_cast hh
    dsimp [interval, w]
    exact abs_le.mpr ⟨by linarith only [hl'], by linarith only [hh']⟩

private theorem layer_window_bounds {D X j n : ℕ} (hn : n ∈ spacedBlockLayer j)
    (hl : X < D * n) (hr : n ≤ D * X) :
    spacedBlockBase j ≤ D * X ∧ X < 2 * D * spacedBlockBase j := by
  obtain ⟨hlo, hhi⟩ := layer_bounds hn
  refine ⟨hlo.trans hr, hl.trans_le ?_⟩
  calc
    D * n ≤ D * (2 * spacedBlockBase j) := Nat.mul_le_mul_left _ hhi.le
    _ = _ := by ring

/-- Once the scale ratio exceeds the window width, two distinct layers
cannot both contribute. -/
private theorem no_later_layer {D X j k : ℕ} (hD : 0 < D) (hjk : j < k)
    (hgrowth : 2 * D ^ 2 ≤ j + 1) (hj : X < 2 * D * spacedBlockBase j)
    (hk : spacedBlockBase k ≤ D * X) : False := by
  have hfar : 2 * D ^ 2 * spacedBlockBase j ≤ spacedBlockBase k :=
    (Nat.mul_le_mul_right _ hgrowth).trans ((base_growth j).trans (base_mono hjk.succ_le))
  have hnear : D * X < 2 * D ^ 2 * spacedBlockBase j := calc
    _ < D * (2 * D * spacedBlockBase j) := Nat.mul_lt_mul_of_pos_left hj hD
    _ = _ := by ring
  exact hnear.not_ge (hfar.trans hk)

theorem hasSublogIntervalCover_spacedBlockLayers : HasSublogIntervalCover spacedBlockLayers := by
  intro D hD δ hδ
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨U, hU⟩ := exists_nat_gt ((D : ℝ) / δ)
  obtain ⟨V, hV⟩ := exists_nat_gt (1 / (δ * Real.log 2))
  let J := 2 * D ^ 2 + D + U + V
  filter_upwards [eventually_ge_atTop (2 * D * spacedBlockBase J)] with X hX
  let relevant (j : ℕ) := spacedBlockBase j ≤ D * X ∧ X < 2 * D * spacedBlockBase j
  have large {j : ℕ} (hj : relevant j) : J < j := by
    by_contra! h
    exact hj.2.not_ge ((Nat.mul_le_mul_left _ (base_mono h)).trans hX)
  by_cases hex : ∃ j, relevant j
  · obtain ⟨j, hj⟩ := hex
    have hjJ := large hj
    dsimp only [J] at hjJ
    have unique_layer {k : ℕ} (hk : relevant k) : k = j := by
      have hkJ := large hk
      dsimp only [J] at hkJ
      rcases lt_trichotomy k j with h | h | h
      · exact (no_later_layer hD h (by omega) hk.2 hj.1).elim
      · exact h
      · exact (no_later_layer hD h (by omega) hj.2 hk.1).elim
    -- Since j ≥ D and j*T ≤ D*X, the entire spacing T is at most X.
    have hstep : spacedBlockStep j ≤ X := Nat.le_of_mul_le_mul_left
      ((Nat.mul_le_mul_right _ (show D ≤ j by omega)).trans hj.1) hD
    have hlog : (j : ℝ) ^ 2 * Real.log 2 ≤ Real.log X := by
      have hpow : (2 : ℝ) ^ (j ^ 2) ≤ X := by exact_mod_cast hstep
      simpa only [Real.log_pow, Nat.cast_pow] using Real.log_le_log (by positivity) hpow
    have hVj : (V : ℝ) ≤ j := by exact_mod_cast (show V ≤ j by omega)
    have hcoeff : 1 ≤ (δ * Real.log 2) * j := calc
      1 ≤ (V : ℝ) * (δ * Real.log 2) := ((div_lt_iff₀ (mul_pos hδ hlog2)).mp hV).le
      _ ≤ (j : ℝ) * (δ * Real.log 2) := mul_le_mul_of_nonneg_right hVj (mul_pos hδ hlog2).le
      _ = _ := mul_comm ..
    have hjlog : (j : ℝ) ≤ δ * Real.log X := calc
      _ = 1 * (j : ℝ) := (one_mul _).symm
      _ ≤ (δ * Real.log 2 * j) * j := mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg j)
      _ = δ * ((j : ℝ) ^ 2 * Real.log 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog hδ.le
    have hUj : (U : ℝ) ≤ j := by exact_mod_cast (show U ≤ j by omega)
    have hscale : (D : ℝ) ≤ j * δ :=
      ((div_lt_iff₀ hδ).mp hU).le.trans (mul_le_mul_of_nonneg_right hUj hδ.le)
    have hwidth : (spacedBlockStep j : ℝ) ≤ δ * X := by
      apply le_of_mul_le_mul_left (a := (j : ℝ)) _ (Nat.cast_pos.mpr (by omega))
      calc
        (j : ℝ) * spacedBlockStep j ≤ (D : ℝ) * X := by exact_mod_cast hj.1
        _ ≤ ((j : ℝ) * δ) * X := mul_le_mul_of_nonneg_right hscale (Nat.cast_nonneg X)
        _ = _ := mul_assoc ..
    obtain ⟨C, hC, hw, hsum, hcover⟩ := cover_layer j
    refine ⟨C, (Nat.cast_le.mpr hC).trans hjlog, hw, ?_, ?_⟩
    · linarith only [hsum, hwidth, Nat.cast_nonneg (α := ℝ) (spacedBlockStep j)]
    · rintro n ⟨k, _, hn⟩ hl hr
      exact hcover n (unique_layer (layer_window_bounds hn hl hr) ▸ hn)
  · refine ⟨∅, by simpa using mul_nonneg hδ.le (Real.log_natCast_nonneg X), by simp, ?_, ?_⟩
    · simpa using mul_nonneg hδ.le (Nat.cast_nonneg (α := ℝ) X)
    · rintro n ⟨j, _, hn⟩ hl hr
      exact (hex ⟨j, layer_window_bounds hn hl hr⟩).elim

theorem hasDensity_zero_spacedBlockLayers : spacedBlockLayers.HasDensity 0 :=
  hasSublogIntervalCover_spacedBlockLayers.hasDensity_zero

theorem hasDensity_zero_preimage_spacedBlockLayers : (s ⁻¹' spacedBlockLayers).HasDensity 0 :=
  hasSublogIntervalCover_spacedBlockLayers.preimage_s

/-- For a total radius budget of `Bⱼ/8`, at most `K + j/4` of the `j`
left endpoints can be covered. Each closed interval of radius `w`
contributes at most `1 + 2w/Tⱼ`, including point intervals. -/
theorem card_spacedBlockStarts_hit_le {j K : ℕ} (C : Finset (ℝ × ℝ)) (hC : C.card ≤ K)
    (hw : ∀ I ∈ C, 0 ≤ I.2) (hsum : (∑ I ∈ C, I.2) ≤ (spacedBlockBase j : ℝ) / 8) :
    (((range j).filter fun i => ∃ I ∈ C, |(spacedBlockStart j i : ℝ) - I.1| ≤ I.2).card : ℝ)
      ≤ K + (j : ℝ) / 4 := by
  let row (I : ℝ × ℝ) := (range j).filter fun i => |(spacedBlockStart j i : ℝ) - I.1| ≤ I.2
  have ht : 0 < (spacedBlockStep j : ℝ) := Nat.cast_pos.mpr (step_pos j)
  have hrow (I : ℝ × ℝ) (hI : I ∈ C) :
      ((row I).card : ℝ) ≤ 2 * I.2 / spacedBlockStep j + 1 := by
    have shift (i : ℕ) : (spacedBlockStep j : ℝ) * i - (I.1 - spacedBlockBase j) =
        (spacedBlockStart j i : ℝ) - I.1 := by
      simp only [spacedBlockStart, Nat.cast_add, Nat.cast_mul]
      ring
    simpa only [row, le_refl, true_and, shift, Nat.cast_one] using
      card_periodic_slope_window_le (M := 1) Nat.one_pos (a := fun _ => (spacedBlockStep j : ℝ))
        (fun _ => rfl) (range j) (I.1 - spacedBlockBase j) (hw I hI) ht
  have hsub : (range j).filter (fun i => ∃ I ∈ C, |(spacedBlockStart j i : ℝ) - I.1| ≤ I.2)
      ⊆ C.biUnion row := by
    intro i hi
    obtain ⟨hir, I, hI, hhit⟩ := mem_filter.mp hi
    exact mem_biUnion.mpr ⟨I, hI, mem_filter.mpr ⟨hir, hhit⟩⟩
  calc
    _ ≤ ((C.biUnion row).card : ℝ) := Nat.cast_le.mpr (card_le_card hsub)
    _ ≤ ∑ I ∈ C, ((row I).card : ℝ) := by exact_mod_cast card_biUnion_le (s := C) (t := row)
    _ ≤ ∑ I ∈ C, (2 * I.2 / spacedBlockStep j + 1) := sum_le_sum hrow
    _ = 2 * (∑ I ∈ C, I.2) / spacedBlockStep j + C.card := by
      simp [sum_add_distrib, sum_div, mul_sum]
    _ ≤ 2 * ((spacedBlockBase j : ℝ) / 8) / spacedBlockStep j + K := by gcongr
    _ = K + (j : ℝ) / 4 := by
      simp only [spacedBlockBase, Nat.cast_mul]
      field_simp
      ring

private theorem start_mem_layer {j i : ℕ} (hi : i < j) : spacedBlockStart j i ∈ spacedBlockLayer j := by
  have hj : 0 < j := Nat.zero_lt_of_lt hi
  have hstep : j ≤ spacedBlockStep j := calc
    j = j * 1 := (Nat.mul_one _).symm
    _ ≤ j * j := Nat.mul_le_mul_left _ hj
    _ ≤ _ := by simpa [sq] using sq_le_step j
  exact mem_spacedBlockLayer.mpr ⟨i, hi, le_rfl, Nat.lt_add_of_pos_right (Nat.div_pos hstep hj)⟩

/-- In the window at `X = Bⱼ`, every admissible family misses a left
endpoint as soon as `K + j/4 < j`. The witness lies strictly outside
every closed interval. -/
theorem exists_missed_spacedBlockStart {j K : ℕ} (hj : 4 * K < 3 * j)
    (C : Finset (ℝ × ℝ)) (hC : C.card ≤ K) (hw : ∀ I ∈ C, 0 ≤ I.2)
    (hsum : (∑ I ∈ C, I.2) ≤ (spacedBlockBase j : ℝ) / 8) :
    ∃ i < j, spacedBlockStart j i ∈ spacedBlockLayers ∧
      spacedBlockBase j < 2 * spacedBlockStart j i ∧ spacedBlockStart j i ≤ 2 * spacedBlockBase j ∧
      ∀ I ∈ C, I.2 < |(spacedBlockStart j i : ℝ) - I.1| := by
  have hj0 : 0 < j := by omega
  have hmiss : ∃ i < j, ∀ I ∈ C, I.2 < |(spacedBlockStart j i : ℝ) - I.1| := by
    by_contra! h
    have hall : (range j).filter (fun i => ∃ I ∈ C, |(spacedBlockStart j i : ℝ) - I.1| ≤ I.2)
        = range j := filter_eq_self.mpr fun i hi => h i (mem_range.mp hi)
    have hbound := card_spacedBlockStarts_hit_le C hC hw hsum
    rw [hall, card_range] at hbound
    have hj' : 4 * (K : ℝ) < 3 * (j : ℝ) := by exact_mod_cast hj
    linarith only [hj', hbound]
  obtain ⟨i, hi, hfar⟩ := hmiss
  have hn := start_mem_layer hi
  obtain ⟨hl, hr⟩ := layer_bounds hn
  have hbase : 0 < spacedBlockBase j := Nat.mul_pos hj0 (step_pos j)
  exact ⟨i, hi, ⟨j, hj0, hn⟩, by omega, hr.le, hfar⟩

/-- For each fixed `K`, the obstruction at `D = 2` and `δ = 1/8` occurs
at arbitrarily large layer bases, uniformly over the centers and radii. -/
theorem frequently_spacedBlockLayers_misses_totalRadiusCover (K : ℕ) :
    ∃ᶠ X : ℕ in atTop, ∃ j : ℕ, 0 < j ∧ X = spacedBlockBase j ∧
      ∀ C : Finset (ℝ × ℝ), C.card ≤ K → (∀ I ∈ C, 0 ≤ I.2) → (∑ I ∈ C, I.2) ≤ (1 / 8 : ℝ) * X →
        ∃ n ∈ spacedBlockLayers, X < 2 * n ∧ n ≤ 2 * X ∧ ∀ I ∈ C, I.2 < |(n : ℝ) - I.1| := by
  apply frequently_atTop.mpr
  intro N
  let j := 2 * K + N + 1
  have hj : 4 * K < 3 * j := by dsimp [j]; omega
  refine ⟨spacedBlockBase j, (show N ≤ j by dsimp [j]; omega).trans
    (Nat.le_mul_of_pos_right _ (step_pos j)), j, by dsimp [j]; omega, rfl, ?_⟩
  intro C hC hw hsum
  obtain ⟨i, _, hn, hl, hr, hfar⟩ := exists_missed_spacedBlockStart hj C hC hw (by linarith only [hsum])
  exact ⟨spacedBlockStart j i, hn, hl, hr, hfar⟩

theorem not_hasSmallTotalRadiusCover_spacedBlockLayers : ¬ HasSmallTotalRadiusCover spacedBlockLayers := by
  intro h
  obtain ⟨K, hcover⟩ := h 2 (by decide) (1 / 8) (by norm_num)
  obtain ⟨X, ⟨_, _, _, hmiss⟩, C, hc, hw, hsum, hhit⟩ :=
    ((frequently_spacedBlockLayers_misses_totalRadiusCover K).and_eventually hcover).exists
  obtain ⟨n, hn, hl, hr, hfar⟩ := hmiss C hc hw hsum
  obtain ⟨I, hI, hh⟩ := hhit n hn hl hr
  exact (hfar I hI).not_ge hh

end ErdosSwarm.Erdos955

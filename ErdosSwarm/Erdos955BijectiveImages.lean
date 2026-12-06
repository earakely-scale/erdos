import ErdosSwarm.Erdos955AliquotGrowth
import ErdosSwarm.Erdos955InjectiveContraction

/-!
# Forward images of density-zero sets under the aliquot sum

Suppose the aliquot sum is a bijection on a set `P`. If it sends each
density-zero subset of `P` to a density-zero set, then `P` has density zero.
For endpoints with ratio separated above one, ratio stability forces a small
predecessor at any fixed depth outside the image of a density-zero set.
The short-interval estimate at one and the density-zero theorem for
nonincreasing inputs account for the other endpoints.
-/

namespace ErdosSwarm.Erdos955

open Filter Finset
open _root_.Erdos955 (s)
open scoped Classical Topology

/-- An endpoint of ratio greater than `1 + 3 * η` has a predecessor below
`X / (1 + η) ^ k` unless it is the image of a start with a ratio deviation.
Counting these predecessors only requires surjectivity on `P`. -/
theorem card_aliquot_expanding_endpoints_le {P : Set ℕ} (hsurj : Set.SurjOn s P P)
    (k X : ℕ) {η : ℝ} (hη : 0 < η) :
    ((range X).filter (· ∈ (P ∩ {x | 1 + 3 * η < aliquotRatio x}) \
      ((s^[k]) '' (P ∩ aliquotRatioDeviationSet k η)))).card ≤ ⌈(X : ℝ) / (1 + η) ^ k⌉₊ := by
  let M := ⌈(X : ℝ) / (1 + η) ^ k⌉₊
  apply le_trans (b := ((range M).image (s^[k])).card) (card_le_card ?_)
    (card_image_le.trans (card_range M).le)
  intro x hx
  obtain ⟨hxX, ⟨hxP, hr⟩, hexc⟩ := mem_filter.mp hx
  obtain ⟨y, hyP, rfl⟩ := hsurj.iterate k hxP
  have hclose (j : ℕ) (hj : j ≤ k) : |aliquotRatio (s^[j] y) - aliquotRatio y| < η :=
    lt_of_not_ge fun hd => hexc ⟨y, ⟨hyP, j, hj, hd⟩, rfl⟩
  have hdrop : y ∉ aliquotRatioDropSet k η := by
    rintro ⟨j, hj, hd⟩
    linarith only [(abs_lt.mp (hclose j hj)).1, hd]
  have hfactor : 1 + η ≤ max 0 (aliquotRatio y - η) := by
    apply le_trans _ (le_max_right ..)
    change 1 + 3 * η < aliquotRatio (s^[k] y) at hr
    linarith only [hr, (abs_lt.mp (hclose k le_rfl)).2]
  have hgrowth := (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hfactor k) (Nat.cast_nonneg y)).trans
    (mul_pow_le_iterate_s_of_notMem_aliquotRatioDropSet hdrop k le_rfl)
  exact mem_image.mpr ⟨y, mem_range.mpr (Nat.lt_ceil.mpr
    ((lt_div_iff₀ (pow_pos (by positivity) k)).mpr
      (hgrowth.trans_lt (Nat.cast_lt.mpr (mem_range.mp hxX))))), rfl⟩

private theorem hasDensity_zero_high_ratio_of_image {P : Set ℕ} (hP : Set.BijOn s P P)
    (himage : ∀ A ⊆ P, A.HasDensity 0 → (s '' A).HasDensity 0) {η : ℝ} (hη : 0 < η) :
    (P ∩ {x | 1 + 3 * η < aliquotRatio x}).HasDensity 0 := by
  have hiter (A : Set ℕ) (hA : A ⊆ P) (hz : A.HasDensity 0) (k : ℕ) :
      ((s^[k]) '' A).HasDensity 0 := by
    induction k with
    | zero => simpa using hz
    | succ k ih =>
      rw [Function.iterate_succ', Set.image_comp]
      exact himage _ (Set.image_subset_iff.mpr fun _ ha => hP.mapsTo.iterate k (hA ha)) ih
  let H := P ∩ {x | 1 + 3 * η < aliquotRatio x}
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun X => ha.trans_le (by positivity), ?_⟩
  intro δ hδ
  have hc : 0 < 1 + η := by positivity
  have hlt : (1 + η)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hc.le) hlt
  obtain ⟨k, hk⟩ := (hpow.eventually_lt_const (half_pos hδ)).exists
  let E := (s^[k]) '' (P ∩ aliquotRatioDeviationSet k η)
  have hE : E.HasDensity 0 := hiter _ Set.inter_subset_left
    (hasDensity_zero_aliquotRatioDeviationSet_of_injOn hP.mapsTo hP.injOn k hη) k
  have hceil : Tendsto (fun X : ℕ => (⌈(X : ℝ) / (1 + η) ^ k⌉₊ : ℝ) / X)
      atTop (𝓝 ((1 + η)⁻¹ ^ k)) := by
    simpa only [Function.comp_def, div_eq_mul_inv, inv_pow, mul_comm] using
      (tendsto_nat_ceil_mul_div_atTop (pow_nonneg (inv_nonneg.mpr hc.le) k)).comp
        tendsto_natCast_atTop_atTop
  have hcover : H ⊆ E ∪ (H \ E) := fun x hx =>
    (em (x ∈ E)).imp_right fun he => ⟨hx, he⟩
  filter_upwards [hE.eventually_lt_const (half_pos hδ), hceil.eventually_lt_const hk]
    with X hEX hX
  have hgood : (H \ E).partialDensity Set.univ X < δ / 2 := by
    rw [partialDensity_eq_filter]
    exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (card_aliquot_expanding_endpoints_le hP.surjOn k X hη)) (Nat.cast_nonneg X)).trans_lt hX
  exact (partialDensity_le_add_of_subset_union hcover X).trans_lt
    ((add_lt_add hEX hgood).trans_eq (add_halves δ))

/-- A set on which the aliquot sum acts bijectively has density zero exactly
when forward images of all its density-zero subsets have density zero. -/
theorem hasDensity_zero_iff_image_of_aliquot_bijOn {P : Set ℕ} (hP : Set.BijOn s P P) :
    P.HasDensity 0 ↔ ∀ A ⊆ P, A.HasDensity 0 → (s '' A).HasDensity 0 := by
  constructor
  · intro hz A hA _
    exact tendsto_const_nhds.squeeze hz (fun _ => by positivity)
      (partialDensity_mono_nat (Set.image_subset_iff.mpr fun _ ha => hP.mapsTo (hA ha)))
  · intro himage
    refine tendsto_order.2 ⟨fun a ha => .of_forall fun X => ha.trans_le (by positivity), ?_⟩
    intro δ hδ
    have hthird : 0 < δ / 3 := by positivity
    obtain ⟨ρ, hρ, hwindow⟩ := exists_radius_upperDensity_aliquotRatio_lt hthird
    let W := {n : ℕ | |aliquotRatio n - 1| ≤ ρ}
    let D := P ∩ {n : ℕ | s n ≤ n}
    let H := P ∩ {n | 1 + 3 * (ρ / 3) < aliquotRatio n}
    have hcover : P ⊆ W ∪ (D ∪ H) := by
      intro n hn
      by_cases hd : s n ≤ n
      · exact Or.inr (Or.inl ⟨hn, hd⟩)
      by_cases hw : n ∈ W
      · exact Or.inl hw
      have hnpos : 0 < n := Nat.pos_of_ne_zero fun hz => hd (by simp [hz, show s 0 = 0 by decide])
      have hr : 1 < aliquotRatio n :=
        (one_lt_div (Nat.cast_pos.mpr hnpos)).mpr (Nat.cast_lt.mpr (lt_of_not_ge hd))
      change ¬ |aliquotRatio n - 1| ≤ ρ at hw
      rw [abs_of_pos (sub_pos.mpr hr)] at hw
      exact Or.inr (Or.inr ⟨hn, by dsimp; linarith only [lt_of_not_ge hw]⟩)
    have hw : ∀ᶠ X in atTop, W.partialDensity Set.univ X < δ / 3 :=
      eventually_lt_of_limsup_lt (hwindow 1)
        (isBoundedUnder_of ⟨1, W.partialDensity_le_one Set.univ⟩)
    have hd : D.HasDensity 0 := hasDensity_zero_nonincreasing_aliquot_of_injOn hP.mapsTo hP.injOn
    have hh : H.HasDensity 0 := hasDensity_zero_high_ratio_of_image hP himage (div_pos hρ (by norm_num))
    filter_upwards [hw, hd.eventually_lt_const hthird, hh.eventually_lt_const hthird] with X hW hD hH
    have hsum := partialDensity_le_add_of_subset_union (A := D ∪ H) (B := D) (E := H)
      Set.Subset.rfl X
    exact (partialDensity_le_add_of_subset_union hcover X).trans_lt (by linarith only [hsum, hW, hD, hH])

/-- The image criterion for all periodic inputs, with arbitrary positive return times. -/
theorem hasDensity_zero_periodicPts_iff_image :
    (Function.periodicPts s).HasDensity 0 ↔
      ∀ A ⊆ Function.periodicPts s, A.HasDensity 0 → (s '' A).HasDensity 0 :=
  hasDensity_zero_iff_image_of_aliquot_bijOn (Function.bijOn_periodicPts s)

end ErdosSwarm.Erdos955

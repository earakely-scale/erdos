import ErdosSwarm.Erdos501Gladysz

/-!
# Erdős Problem 501: an independent triple in the closed case

We prove `Erdos501.erdos_501.variants.closed_size3`: if every `A x` (for `x : ℝ`) is closed
with Lebesgue measure `< 1`, then some three distinct reals are pairwise independent
(`x ∉ A y` for distinct `x, y` of the set).

Notation: `missing A p = {x | ratIoo p ∩ A x = ∅}` for a rational interval `ratIoo p`
(from `ErdosSwarm.Erdos501Gladysz`).

1. `prod_bound` (Tonelli). For a measurable `Q ⊆ ℝ × ℝ` and a measurable `E`: if a.e. `x ∈ E`
   has `a ≤ volume ({y | (x, y) ∈ Q} ∩ E)` and a.e. `y ∈ E` has
   `volume ({x | (x, y) ∈ Q} ∩ E) ≤ b`, then `a * volume E ≤ b * volume E`.
2. `volume_le_two` (Gładysz's argument, for an arbitrary set). If `S ⊆ ℝ` has finite outer
   measure and contains no independent pair, then `volume S ≤ 2`. Take
   `Q = ⋃_p closure (missing A p ∩ S) ×ˢ ratIoo p` and `E = toMeasurable volume S`. For
   `x ∈ S` the section `{y | (x, y) ∈ Q}` contains `(A x)ᶜ`; for `y ∈ S` the section
   `{x | (x, y) ∈ Q}` lies in the closed set `A y ∪ {y}`. Both section measures are measurable
   in the point, so the bounds hold on measurable sets containing `S`, hence a.e. on the hull
   `E`. Then `(volume E - 1) * volume E ≤ volume E`.
3. `closed_size3`. Suppose there is no independent triple, and let `J = (0, 5)`. For each `v`,
   the set `C v = {u | u ≠ v ∧ u ∉ A v ∧ v ∉ A u}` contains no independent pair (with `v` it
   would form a triple), so `volume (C v ∩ J) ≤ 2` and `T v = {u | v ∉ A u}` has
   `volume (T v ∩ J) ≤ 3`. Let `Q₂ = ⋃_p toMeasurable volume (missing A p) ×ˢ ratIoo p`.
   Every `u` has `{v | (u, v) ∈ Q₂} ⊇ (A u)ᶜ`, of measure `≥ 4` on `J`. For each `v`,
   `{u | (u, v) ∈ Q₂} ∩ J` lies in `toMeasurable (T v ∩ J)` up to a null set, because
   `missing A p ⊆ T v` whenever `v ∈ ratIoo p`. Tonelli gives `4 * 5 ≤ 3 * 5`.
-/

namespace ErdosSwarm.Erdos501

open Set MeasureTheory

/-- A point outside the closed set `A x` lies in a rational interval that `A x` misses. -/
theorem exists_ratIoo_of_notMem (A : ℝ → Set ℝ) (hcl : ∀ x, IsClosed (A x)) {x y : ℝ}
    (hy : y ∉ A x) : ∃ p : ℚ × ℚ, y ∈ ratIoo p ∧ x ∈ missing A p := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hcl x).isOpen_compl y hy
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show y - ε < y by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show y < y + ε by linarith)
  refine ⟨(a, b), ⟨ha2, hb1⟩, ?_⟩
  show Disjoint (ratIoo (a, b)) (A x)
  rw [Set.disjoint_left]
  intro z hz
  apply hball
  rw [Real.ball_eq_Ioo]
  exact ⟨ha1.trans hz.1, hz.2.trans hb2⟩

/-- A measurable set containing `S` contains almost every point of the hull of `S`. -/
theorem ae_mem_of_subset {S F : Set ℝ} (hF : MeasurableSet F) (hSF : S ⊆ F) :
    ∀ᵐ x, x ∈ toMeasurable volume S → x ∈ F := by
  have h0 : volume (toMeasurable volume S ∩ Fᶜ) = 0 := by
    rw [Measure.measure_toMeasurable_inter_of_sFinite hF.compl]
    have : S ∩ Fᶜ = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and,
        not_not]
      exact fun hx => hSF hx
    rw [this, measure_empty]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx hxE
  by_contra hxF
  exact hx ⟨hxE, hxF⟩

/-- Tonelli on `E × E`: lower bounds for the `x`-sections and upper bounds for the
`y`-sections of `Q` compare as `a * volume E ≤ b * volume E`. -/
theorem prod_bound {Q : Set (ℝ × ℝ)} (hQ : MeasurableSet Q) {E : Set ℝ} (hE : MeasurableSet E)
    {a b : ENNReal} (ha : ∀ᵐ x, x ∈ E → a ≤ volume (Prod.mk x ⁻¹' Q ∩ E))
    (hb : ∀ᵐ y, y ∈ E → volume ((fun x => (x, y)) ⁻¹' Q ∩ E) ≤ b) :
    a * volume E ≤ b * volume E := by
  set Q' : Set (ℝ × ℝ) := Q ∩ E ×ˢ E with hQ'
  have hmeas : MeasurableSet Q' := hQ.inter (hE.prod hE)
  have hlow : a * volume E ≤ (volume.prod volume) Q' := by
    rw [Measure.prod_apply hmeas, ← lintegral_indicator_const hE a]
    refine lintegral_mono_ae ?_
    filter_upwards [ha] with x hx
    by_cases hxE : x ∈ E
    · rw [indicator_of_mem hxE]
      refine (hx hxE).trans (measure_mono ?_)
      intro y hy
      exact ⟨hy.1, hxE, hy.2⟩
    · rw [indicator_of_notMem hxE]
      exact zero_le
  have hup : (volume.prod volume) Q' ≤ b * volume E := by
    rw [Measure.prod_apply_symm hmeas, ← lintegral_indicator_const hE b]
    refine lintegral_mono_ae ?_
    filter_upwards [hb] with y hy
    by_cases hyE : y ∈ E
    · rw [indicator_of_mem hyE]
      refine (measure_mono ?_).trans (hy hyE)
      intro x hx
      exact ⟨hx.1, hx.2.1⟩
    · rw [indicator_of_notMem hyE]
      have hempty : (fun x => (x, y)) ⁻¹' Q' = ∅ := by
        ext x
        simp only [mem_preimage, mem_empty_iff_false, iff_false]
        exact fun hx => hyE hx.2.2
      rw [hempty, measure_empty]
  exact hlow.trans hup

/-- **Gładysz's argument for an arbitrary set.** If every `A x` is closed with measure `≤ 1`
and `S` (of finite outer measure) contains no independent pair, then `volume S ≤ 2`. -/
theorem volume_le_two (A : ℝ → Set ℝ) (hcl : ∀ x, IsClosed (A x))
    (hvol : ∀ x, volume (A x) ≤ 1) {S : Set ℝ} (hfin : volume S ≠ ⊤)
    (key : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → y ∉ A x → x ∈ A y) : volume S ≤ 2 := by
  set E := toMeasurable volume S with hEdef
  have hE : MeasurableSet E := measurableSet_toMeasurable _ _
  have hvE : volume E = volume S := measure_toMeasurable S
  set Q : Set (ℝ × ℝ) := ⋃ p : ℚ × ℚ, closure (missing A p ∩ S) ×ˢ ratIoo p with hQdef
  have hQ : MeasurableSet Q :=
    MeasurableSet.iUnion fun _ => isClosed_closure.measurableSet.prod measurableSet_Ioo
  have hQE : MeasurableSet (Q ∩ univ ×ˢ E) := hQ.inter (MeasurableSet.univ.prod hE)
  have hQE' : MeasurableSet (Q ∩ E ×ˢ univ) := hQ.inter (hE.prod MeasurableSet.univ)
  -- x-sections: measurable in x, and large for x ∈ S
  have hFm : MeasurableSet {x | volume E - 1 ≤ volume (Prod.mk x ⁻¹' Q ∩ E)} := by
    have hm : Measurable fun x => volume (Prod.mk x ⁻¹' (Q ∩ univ ×ˢ E)) :=
      measurable_measure_prodMk_left hQE
    have heq : (fun x => volume (Prod.mk x ⁻¹' (Q ∩ univ ×ˢ E))) =
        fun x => volume (Prod.mk x ⁻¹' Q ∩ E) := by
      funext x
      congr 1
      ext y
      simp
    rw [heq] at hm
    exact measurableSet_le measurable_const hm
  have hSF : S ⊆ {x | volume E - 1 ≤ volume (Prod.mk x ⁻¹' Q ∩ E)} := by
    intro x hx
    have hsub : E \ A x ⊆ Prod.mk x ⁻¹' Q ∩ E := by
      intro y hy
      refine ⟨?_, hy.1⟩
      obtain ⟨p, hyp, hxp⟩ := exists_ratIoo_of_notMem A hcl hy.2
      exact mem_iUnion.2 ⟨p, subset_closure ⟨hxp, hx⟩, hyp⟩
    calc volume E - 1 ≤ volume E - volume (A x) := tsub_le_tsub_left (hvol x) _
      _ ≤ volume (E \ A x) := le_measure_sdiff
      _ ≤ _ := measure_mono hsub
  -- y-sections: measurable in y, and small for y ∈ S
  have hGm : MeasurableSet {y | volume ((fun x => (x, y)) ⁻¹' Q ∩ E) ≤ 1} := by
    have hm : Measurable fun y => volume ((fun x => (x, y)) ⁻¹' (Q ∩ E ×ˢ univ)) :=
      measurable_measure_prodMk_right hQE'
    have heq : (fun y => volume ((fun x => (x, y)) ⁻¹' (Q ∩ E ×ˢ univ))) =
        fun y => volume ((fun x => (x, y)) ⁻¹' Q ∩ E) := by
      funext y
      congr 1
      ext x
      simp
    rw [heq] at hm
    exact measurableSet_le hm measurable_const
  have hSG : S ⊆ {y | volume ((fun x => (x, y)) ⁻¹' Q ∩ E) ≤ 1} := by
    intro y hy
    have hsub : (fun x => (x, y)) ⁻¹' Q ∩ E ⊆ A y ∪ {y} := by
      intro x hx
      obtain ⟨p, hxp, hyp⟩ := mem_iUnion.1 hx.1
      have hcover : missing A p ∩ S ⊆ A y ∪ {y} := by
        intro x' hx'
        by_cases hxy : x' = y
        · exact Or.inr hxy
        · exact Or.inl (key x' hx'.2 y hy hxy (Set.disjoint_left.1 hx'.1 hyp))
      exact closure_minimal hcover ((hcl y).union isClosed_singleton) hxp
    calc volume ((fun x => (x, y)) ⁻¹' Q ∩ E) ≤ volume (A y ∪ {y}) := measure_mono hsub
      _ ≤ volume (A y) + volume ({y} : Set ℝ) := measure_union_le _ _
      _ = volume (A y) := by rw [Real.volume_singleton, add_zero]
      _ ≤ 1 := hvol y
  have hb := prod_bound hQ hE (ae_mem_of_subset hFm hSF) (ae_mem_of_subset hGm hSG)
  rw [hvE] at hb
  by_cases h0 : volume S = 0
  · rw [h0]
    exact zero_le
  have h1 : volume S - 1 ≤ 1 := (ENNReal.mul_le_mul_iff_left h0 hfin).1 hb
  calc volume S ≤ 1 + 1 := tsub_le_iff_right.1 h1
    _ = 2 := one_add_one_eq_two

/-- **Closed case, size 3.** If every `A x` is closed with measure `< 1`, some three distinct
reals are pairwise independent. -/
theorem closed_size3 : type_of% @Erdos501.erdos_501.variants.closed_size3 := by
  intro A hcl hvol
  by_contra! hno
  have hvol' : ∀ x, volume (A x) ≤ 1 := fun x => (hvol x).le
  set J : Set ℝ := Ioo 0 5 with hJdef
  have hJ : MeasurableSet J := measurableSet_Ioo
  have hvJ : volume J = 5 := by simp [hJdef, Real.volume_Ioo]
  -- outer measure bound for `T v = {u | v ∉ A u}` on `J`
  have hT : ∀ v, volume ({u | v ∉ A u} ∩ J) ≤ 3 := by
    intro v
    set C : Set ℝ := {u | u ≠ v ∧ u ∉ A v ∧ v ∉ A u} ∩ J with hCdef
    have hC : volume C ≤ 2 := by
      refine volume_le_two A hcl hvol' ?_ ?_
      · exact ne_top_of_le_ne_top (by rw [hvJ]; exact ENNReal.ofNat_ne_top)
          (measure_mono inter_subset_right)
      · intro x hx y hy hxy hyx
        by_contra hxy'
        apply hno {v, x, y}
        · exact (Set.ncard_eq_three.2 ⟨v, x, y, hx.1.1.symm, hy.1.1.symm, hxy, rfl⟩).ge
        · rw [Set.pairwise_insert, Set.pairwise_pair]
          refine ⟨fun _ => ⟨hxy', hyx⟩, ?_⟩
          intro w hw _
          rcases hw with rfl | rfl
          · exact ⟨hx.1.2.2, hx.1.2.1⟩
          · exact ⟨hy.1.2.2, hy.1.2.1⟩
    have hsub : {u | v ∉ A u} ∩ J ⊆ C ∪ A v ∪ {v} := by
      intro u hu
      by_cases huv : u = v
      · exact Or.inr huv
      by_cases huA : u ∈ A v
      · exact Or.inl (Or.inr huA)
      · exact Or.inl (Or.inl ⟨⟨huv, huA, hu.1⟩, hu.2⟩)
    calc volume ({u | v ∉ A u} ∩ J) ≤ volume (C ∪ A v ∪ {v}) := measure_mono hsub
      _ ≤ volume (C ∪ A v) + volume ({v} : Set ℝ) := measure_union_le _ _
      _ ≤ volume C + volume (A v) + 0 := by
          rw [Real.volume_singleton]
          exact add_le_add (measure_union_le _ _) le_rfl
      _ ≤ 2 + 1 + 0 := by gcongr; exact hvol' v
      _ = 3 := by norm_num
  set H : ℚ × ℚ → Set ℝ := fun p => toMeasurable volume (missing A p) with hHdef
  set Q : Set (ℝ × ℝ) := ⋃ p : ℚ × ℚ, H p ×ˢ ratIoo p with hQdef
  have hQ : MeasurableSet Q :=
    MeasurableSet.iUnion fun _ => (measurableSet_toMeasurable _ _).prod measurableSet_Ioo
  -- u-sections contain `(A u)ᶜ`
  have ha : ∀ᵐ u, u ∈ J → (4 : ENNReal) ≤ volume (Prod.mk u ⁻¹' Q ∩ J) := by
    refine Filter.Eventually.of_forall fun u _ => ?_
    have hsub : J \ A u ⊆ Prod.mk u ⁻¹' Q ∩ J := by
      intro v hv
      refine ⟨?_, hv.1⟩
      obtain ⟨p, hvp, hup⟩ := exists_ratIoo_of_notMem A hcl hv.2
      exact mem_iUnion.2 ⟨p, subset_toMeasurable _ _ hup, hvp⟩
    calc (4 : ENNReal) = 5 - 1 :=
          (ENNReal.sub_eq_of_eq_add ENNReal.one_ne_top (by norm_num)).symm
      _ ≤ volume J - volume (A u) := by rw [hvJ]; exact tsub_le_tsub_left (hvol' u) _
      _ ≤ volume (J \ A u) := le_measure_sdiff
      _ ≤ _ := measure_mono hsub
  -- v-sections lie in the hull of `T v ∩ J` up to a null set
  have hb : ∀ᵐ v, v ∈ J → volume ((fun u => (u, v)) ⁻¹' Q ∩ J) ≤ 3 := by
    refine Filter.Eventually.of_forall fun v _ => ?_
    set M := toMeasurable volume ({u | v ∉ A u} ∩ J) with hMdef
    have hM : MeasurableSet M := measurableSet_toMeasurable _ _
    have hnull : ∀ p : ℚ × ℚ, v ∈ ratIoo p → volume (H p ∩ (J \ M)) = 0 := by
      intro p hvp
      rw [hHdef]
      dsimp only
      rw [Measure.measure_toMeasurable_inter_of_sFinite (hJ.diff hM)]
      have : missing A p ∩ (J \ M) = ∅ := by
        ext u
        simp only [mem_inter_iff, mem_sdiff, mem_empty_iff_false, iff_false, not_and]
        intro hu huJ huM
        apply huM
        apply subset_toMeasurable
        exact ⟨Set.disjoint_left.1 hu hvp, huJ⟩
      rw [this, measure_empty]
    have hsub : (fun u => (u, v)) ⁻¹' Q ∩ J ⊆
        M ∪ ⋃ p : ℚ × ℚ, ⋃ (_ : v ∈ ratIoo p), H p ∩ (J \ M) := by
      intro u hu
      by_cases huM : u ∈ M
      · exact Or.inl huM
      · obtain ⟨p, huH, hvp⟩ := mem_iUnion.1 hu.1
        exact Or.inr (mem_iUnion.2 ⟨p, mem_iUnion.2 ⟨hvp, huH, hu.2, huM⟩⟩)
    have hN : volume (⋃ p : ℚ × ℚ, ⋃ (_ : v ∈ ratIoo p), H p ∩ (J \ M)) = 0 :=
      measure_iUnion_null fun p => measure_iUnion_null fun hvp => hnull p hvp
    calc volume ((fun u => (u, v)) ⁻¹' Q ∩ J)
        ≤ volume (M ∪ ⋃ p : ℚ × ℚ, ⋃ (_ : v ∈ ratIoo p), H p ∩ (J \ M)) := measure_mono hsub
      _ ≤ volume M + volume (⋃ p : ℚ × ℚ, ⋃ (_ : v ∈ ratIoo p), H p ∩ (J \ M)) :=
          measure_union_le _ _
      _ = volume ({u | v ∉ A u} ∩ J) := by rw [hN, add_zero, hMdef, measure_toMeasurable]
      _ ≤ 3 := hT v
  have h := prod_bound hQ hJ ha hb
  rw [hvJ] at h
  norm_num at h

end ErdosSwarm.Erdos501

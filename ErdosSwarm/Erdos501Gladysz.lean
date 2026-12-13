import FormalConjectures.ErdosProblems.«501»

/-!
# Erdős Problem 501: Gładysz's theorem (independent pair, closed case)

We prove `Erdos501.erdos_501.variants.gladysz_size2`: if every `A x` (for `x : ℝ`) is closed
with Lebesgue measure `< 1`, then some two distinct reals `x, y` have `x ∉ A y` and `y ∉ A x`.

Proof. Suppose not; then `y ∉ A x` forces `x ∈ A y` for all `x ≠ y` (`mem_of_not_mem`).
For a rational interval `I = (a, b)` let `X I = {x | I ∩ A x = ∅}` and put
`Q = ⋃_I closure (X I) ×ˢ I ⊆ ℝ × ℝ`, a Borel set (countable union of closed × open).

* Rows: if `y ∈ I` and `x ∈ X I`, `x ≠ y`, then `y ∉ A x`, so `x ∈ A y`. Hence
  `X I ⊆ A y ∪ {y}`, a closed set, so `closure (X I) ⊆ A y ∪ {y}`: the `y`-section of `Q`
  has measure `≤ volume (A y) < 1`.
* Columns: `A x` is closed, so every `y ∉ A x` lies in a rational interval `I` disjoint from
  `A x`; then `x ∈ X I`. Hence the `x`-section of `Q` contains `(0, 3) \ A x`, which has
  measure `≥ 3 - 1 = 2`.

On the square `(0, 3)²`, Tonelli's theorem integrates the sections both ways:
`6 ≤ (volume.prod volume) (Q ∩ (0,3)²) ≤ 3`, a contradiction. The closedness of `A y` is
essential (under CH, Sierpiński's well-ordering gives null sets `A x` with no independent pair):
it is what makes `Q` measurable while still controlling its rows.
-/

namespace ErdosSwarm.Erdos501

open Set MeasureTheory

/-- The open interval with rational endpoints `p.1 < p.2`. -/
def ratIoo (p : ℚ × ℚ) : Set ℝ := Ioo (p.1 : ℝ) p.2

/-- The points `x` whose set `A x` misses the rational interval `ratIoo p`. -/
def missing (A : ℝ → Set ℝ) (p : ℚ × ℚ) : Set ℝ := {x | Disjoint (ratIoo p) (A x)}

/-- The Borel set `Q = ⋃_p closure (missing A p) ×ˢ ratIoo p`. -/
def bigQ (A : ℝ → Set ℝ) : Set (ℝ × ℝ) := ⋃ p : ℚ × ℚ, closure (missing A p) ×ˢ ratIoo p

theorem measurableSet_bigQ (A : ℝ → Set ℝ) : MeasurableSet (bigQ A) :=
  MeasurableSet.iUnion fun _ => isClosed_closure.measurableSet.prod measurableSet_Ioo

/-- Columns of `Q`: every `y` outside the closed set `A x` is in the `x`-section of `Q`. -/
theorem mem_bigQ_of_notMem (A : ℝ → Set ℝ) (hcl : ∀ x, IsClosed (A x)) {x y : ℝ}
    (hy : y ∉ A x) : (x, y) ∈ bigQ A := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hcl x).isOpen_compl y hy
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show y - ε < y by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show y < y + ε by linarith)
  refine mem_iUnion.2 ⟨(a, b), subset_closure ?_, ha2, hb1⟩
  show Disjoint (ratIoo (a, b)) (A x)
  rw [Set.disjoint_left]
  intro z hz
  apply hball
  rw [Real.ball_eq_Ioo]
  exact ⟨ha1.trans hz.1, hz.2.trans hb2⟩

/-- Rows of `Q`: without an independent pair, the `y`-section of `Q` lies in `A y ∪ {y}`. -/
theorem fst_mem_of_mem_bigQ (A : ℝ → Set ℝ) (hcl : ∀ x, IsClosed (A x))
    (key : ∀ x y, x ≠ y → y ∉ A x → x ∈ A y) {x y : ℝ} (h : (x, y) ∈ bigQ A) :
    x ∈ A y ∪ {y} := by
  obtain ⟨p, hx, hy⟩ := mem_iUnion.1 h
  have hsub : missing A p ⊆ A y ∪ {y} := by
    intro x' hx'
    by_cases hxy : x' = y
    · exact Or.inr hxy
    · exact Or.inl (key x' y hxy (Set.disjoint_left.1 hx' hy))
  exact closure_minimal hsub ((hcl y).union isClosed_singleton) hx

/-- **Gładysz (1962).** If every `A x` is closed with measure `< 1`, two distinct reals
`x, y` have `x ∉ A y` and `y ∉ A x`. -/
theorem gladysz_size2 : type_of% @Erdos501.erdos_501.variants.gladysz_size2 := by
  intro A hcl hvol
  by_contra! hno
  have key : ∀ x y, x ≠ y → y ∉ A x → x ∈ A y := by
    intro x y hxy hy
    by_contra hx
    apply hno {x, y} (by rw [Set.ncard_pair hxy])
    rw [Set.pairwise_pair]
    exact fun _ => ⟨hx, hy⟩
  set S : Set ℝ := Ioo 0 3 with hSdef
  have hS : volume S = 3 := by simp [hSdef, Real.volume_Ioo]
  set Q' : Set (ℝ × ℝ) := bigQ A ∩ S ×ˢ S with hQ'
  have hmeas : MeasurableSet Q' :=
    (measurableSet_bigQ A).inter (measurableSet_Ioo.prod measurableSet_Ioo)
  -- columns: each `x ∈ S` has a section of measure at least `2`
  have hcol : ∀ x, S.indicator (fun _ => (2 : ENNReal)) x ≤ volume (Prod.mk x ⁻¹' Q') := by
    intro x
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      have hsub : S \ A x ⊆ Prod.mk x ⁻¹' Q' := by
        intro y hy
        exact ⟨mem_bigQ_of_notMem A hcl hy.2, hx, hy.1⟩
      calc (2 : ENNReal) = 3 - 1 := (ENNReal.sub_eq_of_eq_add ENNReal.one_ne_top (by norm_num)).symm
        _ ≤ volume S - volume (A x) := by rw [hS]; exact tsub_le_tsub_left (hvol x).le _
        _ ≤ volume (S \ A x) := le_measure_sdiff
        _ ≤ _ := measure_mono hsub
    · rw [indicator_of_notMem hx]
      exact zero_le
  -- rows: each `y` has a section of measure at most `1`, and `0` off `S`
  have hrow : ∀ y, volume ((fun x => (x, y)) ⁻¹' Q') ≤ S.indicator (fun _ => (1 : ENNReal)) y := by
    intro y
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy]
      have hsub : (fun x => (x, y)) ⁻¹' Q' ⊆ A y ∪ {y} := fun x hx =>
        fst_mem_of_mem_bigQ A hcl key hx.1
      calc volume ((fun x => (x, y)) ⁻¹' Q') ≤ volume (A y ∪ {y}) := measure_mono hsub
        _ ≤ volume (A y) + volume ({y} : Set ℝ) := measure_union_le _ _
        _ = volume (A y) := by rw [Real.volume_singleton, add_zero]
        _ ≤ 1 := (hvol y).le
    · rw [indicator_of_notMem hy]
      have hempty : (fun x => (x, y)) ⁻¹' Q' = ∅ := by
        ext x
        simp only [mem_preimage, mem_empty_iff_false, iff_false]
        exact fun hx => hy hx.2.2
      rw [hempty, measure_empty]
  have hlow : (6 : ENNReal) ≤ (volume.prod volume) Q' := by
    rw [Measure.prod_apply hmeas]
    calc (6 : ENNReal) = 2 * volume S := by rw [hS]; norm_num
      _ = ∫⁻ x, S.indicator (fun _ => (2 : ENNReal)) x := (lintegral_indicator_const
          measurableSet_Ioo 2).symm
      _ ≤ _ := lintegral_mono hcol
  have hup : (volume.prod volume) Q' ≤ (3 : ENNReal) := by
    rw [Measure.prod_apply_symm hmeas]
    calc ∫⁻ y, volume ((fun x => (x, y)) ⁻¹' Q') ≤ ∫⁻ y, S.indicator (fun _ => (1 : ENNReal)) y :=
          lintegral_mono hrow
      _ = 1 * volume S := lintegral_indicator_const measurableSet_Ioo 1
      _ = 3 := by rw [hS, one_mul]
  have := hlow.trans hup
  norm_num at this

end ErdosSwarm.Erdos501

import ErdosSwarm.Erdos588Uniform

/-!
# Coordinate lines in a finite Cartesian grid

The grid with `k` real coordinate values in each of `d` dimensions has `k^d` points.
Any line through two different grid points has a changing coordinate, which separates all
points on that line. The `d * k^(d-1)` coordinate lines each meet the grid in exactly `k` points.
This gives the grid incidence count for the Kárteszi lower bound in Erdős problem 588.
-/

open EuclideanGeometry

namespace ErdosSwarm.Erdos588

noncomputable section

/-- The real point whose coordinates are the entries of a word on `Fin k`. -/
def gridPoint {k d : ℕ} (a : Fin d → Fin k) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ (a i : ℕ)

/-- All points with coordinates in `{0, …, k-1}`. -/
def grid (k d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  Set.range (gridPoint (k := k) (d := d))

@[simp] theorem gridPoint_apply {k d : ℕ} (a : Fin d → Fin k) (i : Fin d) :
    gridPoint a i = (a i : ℕ) := rfl

theorem gridPoint_injective {k d : ℕ} :
    Function.Injective (gridPoint (k := k) (d := d)) := by
  intro a b h
  funext i
  apply Fin.ext
  have hi := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) h
  change ((a i : ℕ) : ℝ) = (b i : ℕ) at hi
  exact_mod_cast hi

theorem grid_finite (k d : ℕ) : (grid k d).Finite := Set.finite_range _

@[simp] theorem grid_ncard (k d : ℕ) : (grid k d).ncard = k ^ d := by
  rw [grid, Set.ncard_range_of_injective gridPoint_injective]
  simp

/-- On a collinear set, any coordinate distinguishing two points distinguishes every pair. -/
private theorem injOn_coord_of_collinear {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hcol : Collinear ℝ A) {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ A) (hy : y ∈ A)
    {i : Fin d} (hi : x i ≠ y i) : Set.InjOn (fun z ↦ z i) A := by
  have hxy : x ≠ y := fun h ↦ hi (h ▸ rfl)
  intro z hz w hw hzw
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp
    (hcol.mem_affineSpan_of_mem_of_ne hx hy hz hxy)
  obtain ⟨s, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp
    (hcol.mem_affineSpan_of_mem_of_ne hx hy hw hxy)
  have hp : t * (y i - x i) + x i = s * (y i - x i) + x i := by
    simpa [AffineMap.lineMap_apply] using hzw
  have hts : t = s := mul_right_cancel₀ (sub_ne_zero.mpr hi.symm) (add_right_cancel hp)
  rw [hts]

/-- No line contains `k+1` grid points when there is at least one coordinate value. -/
theorem grid_nonCollinearFor {k : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    NonCollinearFor (k + 1) (grid k d) := by
  intro A hA hfin hcard hcol
  obtain ⟨x, y, hx, hy, hxy⟩ := (Set.one_lt_ncard_iff hfin).1 (by omega : 1 < A.ncard)
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
    by_contra! hall
    exact hxy (by ext i; exact hall i)
  let digit (a : Fin k) : ℝ := (a : ℕ)
  have hdigit : Function.Injective digit := by
    intro a b hab
    apply Fin.ext
    change ((a : ℕ) : ℝ) = (b : ℕ) at hab
    exact_mod_cast hab
  have hsub : (fun z : EuclideanSpace ℝ (Fin d) ↦ z i) '' A ⊆ Set.range digit := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨a, rfl⟩ := hA hz
    exact ⟨a i, rfl⟩
  have hle := Set.ncard_le_ncard hsub (Set.finite_range digit)
  rw [(injOn_coord_of_collinear hcol hx hy hi).ncard_image,
    Set.ncard_range_of_injective hdigit, Nat.card_fin] at hle
  omega

/-- A point on a coordinate line, with free coordinate `i` and fixed digits `b`. -/
private def axisPoint {k d : ℕ} (i : Fin (d + 1)) (b : Fin d → Fin k) (t : ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (i.insertNth (α := fun _ ↦ ℝ) t fun j ↦ (b j : ℕ))

@[local simp] private theorem axisPoint_same {k d : ℕ} (i : Fin (d + 1)) (b : Fin d → Fin k)
    (t : ℝ) : axisPoint i b t i = t := by
  change i.insertNth (α := fun _ ↦ ℝ) t (fun j ↦ (b j : ℕ)) i = t
  simp

@[local simp] private theorem axisPoint_fixed {k d : ℕ} (i : Fin (d + 1)) (b : Fin d → Fin k)
    (t : ℝ) (j : Fin d) : axisPoint i b t (i.succAbove j) = (b j : ℕ) := by
  change i.insertNth (α := fun _ ↦ ℝ) t (fun j ↦ (b j : ℕ)) (i.succAbove j) = _
  simp

private theorem axisPoint_mem_grid {k d : ℕ} (i : Fin (d + 1)) (b : Fin d → Fin k) (t : Fin k) :
    axisPoint i b (t : ℕ) ∈ grid k (d + 1) := by
  refine ⟨i.insertNth (α := fun _ ↦ Fin k) t b, ?_⟩
  ext j
  by_cases hj : j = i
  · subst j
    simp
  · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj
    simp

private def axisLine {k d : ℕ} (i : Fin (d + 1)) (b : Fin d → Fin k) :
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin (d + 1))) :=
  line[ℝ, axisPoint i b 0, axisPoint i b 1]

private theorem lineMap_axisPoint {k d : ℕ} (i : Fin (d + 1)) (b : Fin d → Fin k) (t : ℝ) :
    AffineMap.lineMap (axisPoint i b 0) (axisPoint i b 1) t = axisPoint i b t := by
  ext j
  by_cases hj : j = i
  · subst j
    simp [AffineMap.lineMap_apply]
  · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj
    simp [AffineMap.lineMap_apply]

private theorem mem_axisLine_iff {k d : ℕ} {i : Fin (d + 1)} {b : Fin d → Fin k}
    {z : EuclideanSpace ℝ (Fin (d + 1))} :
    z ∈ axisLine i b ↔ ∃ t : ℝ, axisPoint i b t = z := by
  simp only [axisLine, mem_affineSpan_pair_iff_exists_lineMap_eq, lineMap_axisPoint]

private theorem axisLine_fixed {k d : ℕ} {i : Fin (d + 1)} {b : Fin d → Fin k}
    {z : EuclideanSpace ℝ (Fin (d + 1))} (hz : z ∈ axisLine i b) (j : Fin d) :
    z (i.succAbove j) = (b j : ℕ) := by
  obtain ⟨t, rfl⟩ := mem_axisLine_iff.mp hz
  simp

private theorem ncard_axisLine_inter_grid {k d : ℕ} (i : Fin (d + 1)) (b : Fin d → Fin k) :
    ((axisLine i b : Set _) ∩ grid k (d + 1)).ncard = k := by
  let point (t : Fin k) := axisPoint i b (t : ℕ)
  have hinter : (axisLine i b : Set _) ∩ grid k (d + 1) = Set.range point := by
    ext z
    constructor
    · rintro ⟨hz, a, rfl⟩
      obtain ⟨t, ht⟩ := mem_axisLine_iff.mp hz
      have hi : t = (a i : ℕ) := by
        simpa using congrArg (fun z : EuclideanSpace ℝ (Fin (d + 1)) ↦ z i) ht
      subst t
      exact ⟨a i, ht⟩
    · rintro ⟨t, rfl⟩
      exact ⟨mem_axisLine_iff.mpr ⟨_, rfl⟩, axisPoint_mem_grid i b t⟩
  have hinj : Function.Injective point := by
    intro a b hab
    apply Fin.ext
    have hi := congrArg (fun z : EuclideanSpace ℝ (Fin (d + 1)) ↦ z i) hab
    simp only [point, axisPoint_same] at hi
    exact_mod_cast hi
  rw [hinter, Set.ncard_range_of_injective hinj, Nat.card_fin]

/-- Different free coordinates give different lines. With the free coordinate fixed, the
remaining coordinates recover the entire label. -/
private theorem axisLine_injective {k d : ℕ} :
    Function.Injective (fun p : Fin (d + 1) × (Fin d → Fin k) ↦ axisLine p.1 p.2) := by
  rintro ⟨i, b⟩ ⟨j, c⟩ heq
  change axisLine i b = axisLine j c at heq
  have hmem (t : ℝ) : axisPoint i b t ∈ axisLine j c :=
    heq ▸ mem_axisLine_iff.mpr ⟨t, rfl⟩
  have hij : i = j := by
    by_contra hne
    obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hne
    have h0 := axisLine_fixed (hmem 0) l
    have h1 := axisLine_fixed (hmem 1) l
    rw [hl, axisPoint_same] at h0 h1
    linarith
  subst j
  refine Prod.ext rfl ?_
  funext l
  apply Fin.ext
  have hl := axisLine_fixed (hmem 0) l
  rw [axisPoint_fixed] at hl
  exact Nat.cast_injective (R := ℝ) hl

/-- The spanned lines that contain exactly `k` points of a configuration in a real vector space.
In the plane this is the definition of `EuclideanGeometry.linesWithPointsFor`. -/
def spannedLinesWith {E : Type*} [AddCommGroup E] [Module ℝ E] (k : ℕ) (S : Set E) :
    Set (AffineSubspace ℝ E) :=
  {L ∈ {line[ℝ, p, q] | (p ∈ S) (q ∈ S) (_ : p ≠ q)} | ((L : Set E) ∩ S).ncard = k}

theorem finite_spannedLinesWith {E : Type*} [AddCommGroup E] [Module ℝ E] (k : ℕ) {S : Set E}
    (hS : S.Finite) : (spannedLinesWith k S).Finite := by
  refine (hS.image2 (fun p q ↦ line[ℝ, p, q]) hS).subset ?_
  rintro L ⟨⟨p, hp, q, hq, -, rfl⟩, -⟩
  exact ⟨p, hp, q, hq, rfl⟩

/-- The `d` choices of a free coordinate and the `k^(d−1)` settings of the others give
different spanned lines, each containing exactly `k` grid points. -/
theorem exists_grid_coordinate_lines {k d : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d) :
    ∃ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))),
      L.card = d * k ^ (d - 1) ∧ (L : Set _) ⊆ spannedLinesWith k (grid k d) := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  let axis (p : Fin (m + 1) × (Fin m → Fin k)) := axisLine p.1 p.2
  refine ⟨Finset.univ.image axis, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (show Function.Injective axis from axisLine_injective)]
    simp
  · intro l hl
    obtain ⟨⟨i, b⟩, _, rfl⟩ := Finset.mem_image.mp hl
    have h0 : axisPoint i b 0 ∈ grid k (m + 1) := by
      simpa using axisPoint_mem_grid i b (⟨0, by omega⟩ : Fin k)
    have h1 : axisPoint i b 1 ∈ grid k (m + 1) := by
      simpa using axisPoint_mem_grid i b (⟨1, by omega⟩ : Fin k)
    have hne : axisPoint i b 0 ≠ axisPoint i b 1 := by
      intro h
      simpa using congrArg (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ z i) h
    exact ⟨⟨_, h0, _, h1, hne, rfl⟩, ncard_axisLine_inter_grid i b⟩

/-- Counting just the coordinate lines gives a lower bound on all spanned lines of size `k`. -/
theorem le_ncard_spannedLinesWith_grid {k d : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d) :
    d * k ^ (d - 1) ≤ (spannedLinesWith k (grid k d)).ncard := by
  obtain ⟨L, hcard, hsub⟩ := exists_grid_coordinate_lines hk hd
  simpa only [Set.ncard_coe_finset, hcard] using
    Set.ncard_le_ncard hsub (finite_spannedLinesWith k (grid_finite k d))

end

end ErdosSwarm.Erdos588

import ErdosSwarm.Erdos588Uniform
import ErdosSwarm.Erdos588Monotone

/-!
# Erdős #588: moving a configuration to the plane along a faithful map

Let `S` be a finite set in a real inner product space `E` with no `k + 1` collinear points, and
let `L` be a finite family of lines, each spanned by two distinct points of `S` and meeting `S` in
exactly `k` points. Suppose `P : E → ℝ²` is injective on `S` and *faithful* on `S`: for
`x, y, z ∈ S`, `P z ∈ line[ℝ, P x, P y] ↔ z ∈ line[ℝ, x, y]`. Then `P '' S` is an admissible
planar configuration of the same size, and `l ↦ line[ℝ, P x, P y]` sends `L` injectively into its
`k`-rich lines. So `L.card ≤ f_k(|S|)` (`card_le_numLinesWithPointsMax_of_faithful`).

* `collinear_of_subset_line`: a set inside `line[ℝ, x, y]` is collinear.
* `nonCollinearFor_image_of_faithful`: `P '' S` has no `k + 1` collinear points (for `k ≥ 1`):
  `k + 1 ≥ 2` collinear image points lie on the line through two of them, so their preimages lie
  on the line through the two preimages.
* `affineSpan_image_inter_eq`: for `l = line[ℝ, x, y]`, the span of `P '' (l ∩ S)` is
  `line[ℝ, P x, P y]`. Using this span as the image line avoids choosing `x, y`.
-/

open EuclideanGeometry

namespace ErdosSwarm.Erdos588

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A set contained in the line through `x` and `y` is collinear. -/
theorem collinear_of_subset_line {s : Set E} {x y : E}
    (h : s ⊆ (line[ℝ, x, y] : Set E)) : Collinear ℝ s := by
  refine (collinear_iff_exists_forall_eq_smul_vadd s).2 ⟨x, y -ᵥ x, fun p hp ↦ ?_⟩
  have hp' : (p -ᵥ x) +ᵥ x ∈ line[ℝ, x, y] := by
    rw [vsub_vadd]
    exact h hp
  obtain ⟨r, hr⟩ := vadd_left_mem_affineSpan_pair.1 hp'
  exact ⟨r, by rw [hr, vsub_vadd]⟩

/-- `P` is faithful on `S`: it preserves and reflects "`z` lies on the line through `x, y`" for
points of `S`. -/
def Faithful (P : E → ℝ²) (S : Set E) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, P z ∈ line[ℝ, P x, P y] ↔ z ∈ line[ℝ, x, y]

/-- A faithful map that is injective on `S` keeps "no `k + 1` points collinear", for `k ≥ 1`. -/
theorem nonCollinearFor_image_of_faithful {k : ℕ} (hk : 1 ≤ k) {S : Set E} {P : E → ℝ²}
    (hinj : Set.InjOn P S) (hP : Faithful P S) (hnc : NonCollinearFor (k + 1) S) :
    NonCollinearFor (k + 1) (P '' S) := by
  intro A hAS hAfin hAcard hcol
  -- two distinct points of `A`
  have h1 : 1 < A.ncard := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := (Set.one_lt_ncard hAfin).1 h1
  obtain ⟨x, hx, rfl⟩ := hAS ha
  obtain ⟨y, hy, rfl⟩ := hAS hb
  have hxy : x ≠ y := fun h ↦ hab (h ▸ rfl)
  set B : Set E := {z ∈ S | P z ∈ A} with hB
  have hBS : B ⊆ S := fun z hz ↦ hz.1
  have hBimg : P '' B = A := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz.2
    · intro hw
      obtain ⟨z, hz, rfl⟩ := hAS hw
      exact ⟨z, ⟨hz, hw⟩, rfl⟩
  have hBcard : B.ncard = k + 1 := by
    rw [← hAcard, ← hBimg, (hinj.mono hBS).ncard_image]
  have hBfin : B.Finite := by
    have : (P '' B).Finite := hBimg ▸ hAfin
    exact Set.Finite.of_finite_image this (hinj.mono hBS)
  refine hnc B hBS hBfin hBcard (collinear_of_subset_line (x := x) (y := y) ?_)
  intro z hz
  exact (hP x hx y hy z hz.1).1 (hcol.mem_affineSpan_of_mem_of_ne ha hb hz.2 hab)

/-- For `l = line[ℝ, x, y]` with `x, y ∈ S`, the points of `S` on `l` map exactly onto the points
of `P '' S` on `line[ℝ, P x, P y]`. -/
theorem image_inter_eq_of_faithful {S : Set E} {P : E → ℝ²} (hP : Faithful P S)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    P '' ((line[ℝ, x, y] : Set E) ∩ S) = (line[ℝ, P x, P y] : Set ℝ²) ∩ P '' S := by
  ext w
  constructor
  · rintro ⟨z, ⟨hzl, hzS⟩, rfl⟩
    exact ⟨(hP x hx y hy z hzS).2 hzl, z, hzS, rfl⟩
  · rintro ⟨hwl, z, hzS, rfl⟩
    exact ⟨z, ⟨(hP x hx y hy z hzS).1 hwl, hzS⟩, rfl⟩

/-- For `l = line[ℝ, x, y]` with `x, y ∈ S`, the span of `P '' (l ∩ S)` is
`line[ℝ, P x, P y]`. -/
theorem affineSpan_image_inter_eq {S : Set E} {P : E → ℝ²} (hP : Faithful P S)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    affineSpan ℝ (P '' ((line[ℝ, x, y] : Set E) ∩ S)) = line[ℝ, P x, P y] := by
  refine le_antisymm ?_ ?_
  · rw [affineSpan_le, image_inter_eq_of_faithful hP hx hy]
    exact Set.inter_subset_left
  · refine affineSpan_pair_le_of_mem_of_mem ?_ ?_
    · exact subset_affineSpan ℝ _
        ⟨x, ⟨left_mem_affineSpan_pair ℝ x y, hx⟩, rfl⟩
    · exact subset_affineSpan ℝ _
        ⟨y, ⟨right_mem_affineSpan_pair ℝ x y, hy⟩, rfl⟩

/-- **Transfer.** Let `S` be finite with no `k + 1` collinear points (`k ≥ 1`), and let `L` be a
finite family of lines, each spanned by two distinct points of `S` and meeting `S` in exactly `k`
points. If `P : E → ℝ²` is injective and faithful on `S`, then `L.card ≤ f_k(|S|)`. -/
theorem card_le_numLinesWithPointsMax_of_faithful {k : ℕ} (hk : 1 ≤ k) {S : Set E}
    (hS : S.Finite) (hnc : NonCollinearFor (k + 1) S) (L : Finset (AffineSubspace ℝ E))
    (hL : ∀ l ∈ L, (∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ l = line[ℝ, x, y]) ∧
      ((l : Set E) ∩ S).ncard = k)
    {P : E → ℝ²} (hinj : Set.InjOn P S) (hP : Faithful P S) :
    L.card ≤ Erdos588.numLinesWithPointsMax k S.ncard := by
  set T : Set ℝ² := P '' S with hT
  have hTfin : T.Finite := hS.image P
  have hTcard : T.ncard = S.ncard := hinj.ncard_image
  have hTnc : NonCollinearFor (k + 1) T := nonCollinearFor_image_of_faithful hk hinj hP hnc
  -- the image line of `l`
  let φ : AffineSubspace ℝ E → AffineSubspace ℝ ℝ² := fun l ↦ affineSpan ℝ (P '' ((l : Set E) ∩ S))
  have hφ : ∀ x ∈ S, ∀ y ∈ S, φ (line[ℝ, x, y]) = line[ℝ, P x, P y] :=
    fun x hx y hy ↦ affineSpan_image_inter_eq hP hx hy
  have hmaps : ∀ l ∈ L, φ l ∈ linesWithPointsFor k T := by
    intro l hl
    obtain ⟨⟨x, hx, y, hy, hxy, rfl⟩, hcard⟩ := hL l hl
    refine ⟨⟨P x, ⟨x, hx, rfl⟩, P y, ⟨y, hy, rfl⟩, fun h ↦ hxy (hinj hx hy h), ?_⟩, ?_⟩
    · exact (hφ x hx y hy).symm
    · rw [hφ x hx y hy, ← image_inter_eq_of_faithful hP hx hy,
        (hinj.mono Set.inter_subset_right).ncard_image, hcard]
  have hinjφ : Set.InjOn φ (L : Set (AffineSubspace ℝ E)) := by
    -- `line[x₂, y₂] ≤ line[x₁, y₁]` when their images agree
    have key : ∀ l₁ ∈ L, ∀ l₂ ∈ L, φ l₁ = φ l₂ → l₂ ≤ l₁ := by
      intro l₁ hl₁ l₂ hl₂ h
      obtain ⟨⟨x₁, hx₁, y₁, hy₁, -, rfl⟩, -⟩ := hL l₁ hl₁
      obtain ⟨⟨x₂, hx₂, y₂, hy₂, -, rfl⟩, -⟩ := hL l₂ hl₂
      rw [hφ x₁ hx₁ y₁ hy₁, hφ x₂ hx₂ y₂ hy₂] at h
      refine affineSpan_pair_le_of_mem_of_mem ?_ ?_
      · refine (hP x₁ hx₁ y₁ hy₁ x₂ hx₂).1 ?_
        rw [h]
        exact left_mem_affineSpan_pair ℝ _ _
      · refine (hP x₁ hx₁ y₁ hy₁ y₂ hy₂).1 ?_
        rw [h]
        exact right_mem_affineSpan_pair ℝ _ _
    intro l₁ hl₁ l₂ hl₂ h
    exact le_antisymm (key l₂ hl₂ l₁ hl₁ h.symm) (key l₁ hl₁ l₂ hl₂ h)
  calc L.card = (φ '' (L : Set (AffineSubspace ℝ E))).ncard := by
        rw [hinjφ.ncard_image, Set.ncard_coe_finset]
    _ ≤ (linesWithPointsFor k T).ncard := by
        refine Set.ncard_le_ncard ?_ (finite_linesWithPointsFor k hTfin)
        rintro _ ⟨l, hl, rfl⟩
        exact hmaps l hl
    _ ≤ Erdos588.numLinesWithPointsMax k T.ncard := ncard_le_numLinesWithPointsMax k T hTfin hTnc
    _ = Erdos588.numLinesWithPointsMax k S.ncard := by rw [hTcard]

/-- The transfer with the projection in the form of an existence statement for a linear map, as
the faithful-projection lemma provides it: if some `P : E →ₗ[ℝ] ℝ²` is injective on `S` and
preserves and reflects collinearity with pairs of points of `S`, then `L.card ≤ f_k(|S|)`. -/
theorem card_le_numLinesWithPointsMax_of_projection {k : ℕ} (hk : 1 ≤ k) {S : Set E}
    (hS : S.Finite) (hnc : NonCollinearFor (k + 1) S) (L : Finset (AffineSubspace ℝ E))
    (hL : ∀ l ∈ L, (∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ l = line[ℝ, x, y]) ∧
      ((l : Set E) ∩ S).ncard = k)
    (hproj : ∃ P : E →ₗ[ℝ] ℝ², Set.InjOn P S ∧
      ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, P z ∈ line[ℝ, P x, P y] ↔ z ∈ line[ℝ, x, y]) :
    L.card ≤ Erdos588.numLinesWithPointsMax k S.ncard := by
  obtain ⟨P, hinj, hP⟩ := hproj
  exact card_le_numLinesWithPointsMax_of_faithful hk hS hnc L hL hinj hP

end ErdosSwarm.Erdos588

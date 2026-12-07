import ErdosSwarm.Erdos588Projection
import ErdosSwarm.Erdos588Transfer
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Equal-length directions and rich lines in the plane

For a common squared length `R`, lift the point `z` at level `t` to
`(t, z, ‖z‖² - t²R)`. A horizontal line meets the paraboloid in at most two points.
For a direction `v` of squared length `R`, the lifted points above `x + t • v`
lie on a single line. Their levels distinguish them, and the first two recover
both the starting point and the direction. The faithful planar projection for
Erdős problem 588 therefore preserves this family of rich lines.
-/

open EuclideanGeometry
open scoped RealInnerProductSpace

namespace ErdosSwarm.Erdos588

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private abbrev LayerSpace (E : Type*) := WithLp 2 (ℝ × WithLp 2 (E × ℝ))

private def liftPoint (R t : ℝ) (z : E) : LayerSpace E :=
  WithLp.toLp 2 (t, WithLp.toLp 2 (z, ‖z‖ ^ 2 - t ^ 2 * R))

private theorem norm_add_smul_sq (x v : E) (s : ℝ) :
    ‖x + s • v‖ ^ 2 = ‖x‖ ^ 2 + 2 * s * ⟪x, v⟫ + s ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- A secant in one layer meets the lifted configuration only at its two endpoints. -/
private theorem eq_endpoint_of_horizontal {R t u : ℝ} {x y z : E} (hxy : x ≠ y)
    (hz : liftPoint R u z ∈ line[ℝ, liftPoint R t x, liftPoint R t y]) :
    liftPoint R u z = liftPoint R t x ∨ liftPoint R u z = liftPoint R t y := by
  obtain ⟨s, hs⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz
  have ht := congrArg WithLp.fst hs
  change s * (t - t) + t = u at ht
  simp only [sub_self, mul_zero, zero_add] at ht
  subst u
  have hb := congrArg (fun p : LayerSpace E ↦ p.snd.fst) hs
  change s • (y - x) + x = z at hb
  have hh := congrArg (fun p : LayerSpace E ↦ p.snd.snd) hs
  change s * ((‖y‖ ^ 2 - t ^ 2 * R) - (‖x‖ ^ 2 - t ^ 2 * R)) +
    (‖x‖ ^ 2 - t ^ 2 * R) = ‖z‖ ^ 2 - t ^ 2 * R at hh
  have hy : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y - x⟫ + ‖y - x‖ ^ 2 := by
    simpa using norm_add_smul_sq x (y - x) 1
  rw [← hb, add_comm (s • (y - x)) x, norm_add_smul_sq, hy] at hh
  have hprod : s * (s - 1) * ‖y - x‖ ^ 2 = 0 := by linear_combination -hh
  have hv : ‖y - x‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy.symm))
  have hs01 : s * (s - 1) = 0 := (mul_eq_zero.mp hprod).resolve_right hv
  rcases mul_eq_zero.mp hs01 with h | h
  · exact Or.inl (by simpa [h] using hs.symm)
  · exact Or.inr (by simpa [sub_eq_zero.mp h] using hs.symm)

private def layers (R : ℝ) (k : ℕ) (Z : Set E) : Set (LayerSpace E) :=
  Set.range (fun p : Fin k × Z ↦ liftPoint R (p.1 : ℕ) p.2.val)

omit [InnerProductSpace ℝ E] in
private theorem liftPoint_mem_layers {R : ℝ} {k : ℕ} {Z : Set E} (i : Fin k) {z : E}
    (hz : z ∈ Z) : liftPoint R (i : ℕ) z ∈ layers R k Z :=
  ⟨⟨i, z, hz⟩, rfl⟩

omit [InnerProductSpace ℝ E] in
private theorem layers_ncard (R : ℝ) (k : ℕ) (Z : Set E) :
    (layers R k Z).ncard = k * Z.ncard := by
  have hinj : Function.Injective (fun p : Fin k × Z ↦ liftPoint R (p.1 : ℕ) p.2.val) := by
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    have hi := congrArg WithLp.fst h
    change ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) at hi
    exact Prod.ext (Fin.ext (by exact_mod_cast hi)) (Subtype.ext
      (congrArg (fun p : LayerSpace E ↦ p.snd.fst) h))
  rw [layers, Set.ncard_range_of_injective hinj]
  simp

private theorem layers_nonCollinearFor {k : ℕ} (hk : 2 ≤ k) (R : ℝ) (Z : Set E) :
    NonCollinearFor (k + 1) (layers R k Z) := by
  intro A hA _ hcard hcol
  let level (i : Fin k) : ℝ := (i : ℕ)
  have hmap : ∀ a ∈ A, WithLp.fst a ∈ Set.range level := by
    intro a ha
    obtain ⟨⟨i, z⟩, rfl⟩ := hA ha
    exact ⟨i, rfl⟩
  have hlevels : (Set.range level).ncard = k := by
    rw [Set.ncard_range_of_injective (f := level) (Nat.cast_injective.comp Fin.val_injective),
      Nat.card_fin]
  obtain ⟨a, ha, b, hb, hne, ht⟩ :=
    Set.exists_ne_map_eq_of_ncard_lt_of_maps_to (by omega : (Set.range level).ncard < A.ncard)
      hmap (Set.finite_range level)
  obtain ⟨⟨i, x⟩, rfl⟩ := hA ha
  obtain ⟨⟨j, y⟩, rfl⟩ := hA hb
  change ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) at ht
  have hij : i = j := Fin.ext (by exact_mod_cast ht)
  subst j
  have hxy : x.val ≠ y.val := fun h ↦ hne (congrArg (liftPoint R (i : ℕ)) h)
  have hsub : A ⊆ {liftPoint R (i : ℕ) x.val, liftPoint R (i : ℕ) y.val} := by
    intro c hc
    obtain ⟨⟨j, z⟩, rfl⟩ := hA hc
    exact eq_endpoint_of_horizontal hxy (hcol.mem_affineSpan_of_mem_of_ne ha hb hc hne)
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_pair hne] at hle
  omega

private def directionLine (R : ℝ) (x v : E) : AffineSubspace ℝ (LayerSpace E) :=
  line[ℝ, liftPoint R 0 x, liftPoint R 1 (x + v)]

private theorem base_eq_of_mem_directionLine {R s : ℝ} {x v z : E}
    (hz : liftPoint R s z ∈ directionLine R x v) : z = x + s • v := by
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz
  have hs := congrArg WithLp.fst ht
  change t * (1 - 0) + 0 = s at hs
  simp only [sub_zero, mul_one, add_zero] at hs
  subst s
  have hb := congrArg (fun p : LayerSpace E ↦ p.snd.fst) ht
  change t • (x + v - x) + x = z at hb
  simpa [add_comm] using hb.symm

private theorem trajectory_mem_directionLine {R : ℝ} (x v : E) (hv : ‖v‖ ^ 2 = R) (s : ℝ) :
    liftPoint R s (x + s • v) ∈ directionLine R x v := by
  refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨s, ?_⟩
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change s * (1 - 0) + 0 = s
    ring
  · apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change s • (x + v - x) + x = x + s • v
      simp [add_comm]
    · change s * ((‖x + v‖ ^ 2 - 1 ^ 2 * R) - (‖x‖ ^ 2 - 0 ^ 2 * R)) +
        (‖x‖ ^ 2 - 0 ^ 2 * R) = ‖x + s • v‖ ^ 2 - s ^ 2 * R
      rw [norm_add_sq_real, norm_add_smul_sq, hv]
      ring

private theorem directionLine_injective (R : ℝ) :
    Function.Injective (fun p : E × E ↦ directionLine R p.1 p.2) := by
  rintro ⟨x, v⟩ ⟨y, w⟩ heq
  change directionLine R x v = directionLine R y w at heq
  have h0 : liftPoint R 0 x ∈ directionLine R y w := heq ▸ left_mem_affineSpan_pair ℝ _ _
  have h1 : liftPoint R 1 (x + v) ∈ directionLine R y w := heq ▸ right_mem_affineSpan_pair ℝ _ _
  have hxy : x = y := by simpa using base_eq_of_mem_directionLine h0
  subst y
  exact Prod.ext rfl (by simpa using base_eq_of_mem_directionLine h1)

private theorem ncard_directionLine_inter_layers {k : ℕ} {R : ℝ} {Z : Set E}
    {x v : E} (hv : ‖v‖ ^ 2 = R) (hZ : ∀ i : ℕ, i < k → x + (i : ℝ) • v ∈ Z) :
    ((directionLine R x v : Set _) ∩ layers R k Z).ncard = k := by
  let point (i : Fin k) := liftPoint R (i : ℕ) (x + ((i : ℕ) : ℝ) • v)
  have hset : (directionLine R x v : Set _) ∩ layers R k Z = Set.range point := by
    ext a
    constructor
    · rintro ⟨ha, ⟨i, z⟩, rfl⟩
      exact ⟨i, congrArg (liftPoint R (i : ℕ)) (base_eq_of_mem_directionLine ha).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨trajectory_mem_directionLine x v hv _, liftPoint_mem_layers i (hZ i i.isLt)⟩
  have hinj : Function.Injective point := by
    intro i j h
    have ht := congrArg WithLp.fst h
    change ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) at ht
    exact Fin.ext (by exact_mod_cast ht)
  rw [hset, Set.ncard_range_of_injective hinj, Nat.card_fin]

/-- Given a finite set of starting points `X` and directions `V` of common squared length `R`,
suppose `Z` contains the first `k` points of every progression `x + i • v`. There is then an
admissible planar configuration of `k * Z.ncard` points with at least `X.ncard * V.ncard`
lines containing exactly `k` points. -/
theorem ncard_mul_ncard_le_numLinesWithPointsMax {k : ℕ} (hk : 2 ≤ k) {R : ℝ}
    {X V Z : Set E} (hX : X.Finite) (hV : V.Finite) (hZ : Z.Finite)
    (hR : ∀ v ∈ V, ‖v‖ ^ 2 = R)
    (hXZ : ∀ x ∈ X, ∀ v ∈ V, ∀ i : ℕ, i < k → x + (i : ℝ) • v ∈ Z) :
    X.ncard * V.ncard ≤ _root_.Erdos588.numLinesWithPointsMax k (k * Z.ncard) := by
  classical
  let : Fintype X := hX.fintype
  let : Fintype V := hV.fintype
  let : Fintype Z := hZ.fintype
  let lineOf (p : X × V) := directionLine R p.1.val p.2.val
  let L := Finset.univ.image lineOf
  have hLcard : L.card = X.ncard * V.ncard := by
    have hinj : Function.Injective lineOf :=
      (directionLine_injective R).comp (Subtype.val_injective.prodMap Subtype.val_injective)
    simp [L, Finset.card_image_of_injective _ hinj]
  have hL : ∀ l ∈ L, (∃ a ∈ layers R k Z, ∃ b ∈ layers R k Z, a ≠ b ∧ l = line[ℝ, a, b]) ∧
      ((l : Set _) ∩ layers R k Z).ncard = k := by
    intro l hl
    obtain ⟨⟨x, v⟩, _, rfl⟩ := Finset.mem_image.mp hl
    have hz := hXZ x x.property v v.property
    have h0 : liftPoint R 0 x.val ∈ layers R k Z := by
      simpa using liftPoint_mem_layers (R := R) (⟨0, by omega⟩ : Fin k) (hz 0 (by omega))
    have h1 : liftPoint R 1 (x.val + v.val) ∈ layers R k Z := by
      simpa using liftPoint_mem_layers (R := R) (⟨1, by omega⟩ : Fin k) (hz 1 (by omega))
    exact ⟨⟨_, h0, _, h1, fun h ↦ zero_ne_one (congrArg WithLp.fst h), rfl⟩,
      ncard_directionLine_inter_layers (hR v v.property) hz⟩
  have hfin : (layers R k Z).Finite := Set.finite_range _
  have bound := card_le_numLinesWithPointsMax_of_projection (by omega : 1 ≤ k) hfin
    (layers_nonCollinearFor hk R Z) L hL (exists_faithful_planar_projection hfin)
  rwa [hLcard, layers_ncard] at bound

end

end ErdosSwarm.Erdos588

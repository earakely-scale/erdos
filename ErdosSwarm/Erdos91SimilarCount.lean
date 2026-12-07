import ErdosSwarm.Erdos91

/-!
# Erdős #91: few subsets of a finite planar set are similar to a given set

For finite `A, B ⊆ ℝ²` with `|A| ≥ 2`, at most `2|B|(|B|-1)` subsets of `B` are similar to `A`
(`card_similar_subsets_le`). Fix distinct `a₁, a₂ ∈ A`. A similarity `f` with `f '' A ⊆ B` sends
`(a₁, a₂)` to an ordered pair of distinct points of `B`. If two similarities `f, g` agree at `a₁`
and `a₂`, they have the same ratio, so `h = f⁻¹ ∘ g` preserves distances and fixes `a₁` and `a₂`.
In coordinates relative to `a₁` and the direction `a₂ - a₁`, such an `h` keeps the inner product
with the direction and the absolute value of the cross product, and the sign change of the cross
product is the same at every point. So `h` is the identity or the reflection in the line
`a₁a₂` (`eq_or_eq_lineReflection_of_isometry`), and each ordered pair yields at most two sets.
-/

namespace ErdosSwarm.Erdos91

open _root_.Erdos91 EuclideanGeometry

/-- Two points of `ℝ²` with the same coordinates are equal. -/
lemma eq_of_coord_eq {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- The reflection of `x` in the line through `a` and `b` (meaningful for `a ≠ b`), in
coordinates. -/
noncomputable def lineReflection (a b x : ℝ²) : ℝ² :=
  !₂[a 0 + (((x 0 - a 0) * (b 0 - a 0) + (x 1 - a 1) * (b 1 - a 1)) * (b 0 - a 0)
        - ((x 0 - a 0) * (b 1 - a 1) - (x 1 - a 1) * (b 0 - a 0)) * (b 1 - a 1))
        / ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2),
    a 1 + (((x 0 - a 0) * (b 0 - a 0) + (x 1 - a 1) * (b 1 - a 1)) * (b 1 - a 1)
        + ((x 0 - a 0) * (b 1 - a 1) - (x 1 - a 1) * (b 0 - a 0)) * (b 0 - a 0))
        / ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2)]

/-- The cross product of `x - a` with `b - a`. -/
private noncomputable def cross (a b x : ℝ²) : ℝ :=
  (x 0 - a 0) * (b 1 - a 1) - (x 1 - a 1) * (b 0 - a 0)

/-- Pointwise algebra: a point `y` with the same distances as `x` to `a` and `b` has the same
inner product with `b - a`, a cross product of the same absolute value, and it equals `x` or the
reflection of `x` according to the sign of the cross product. -/
private lemma pointwise_algebra (a0 a1 b0 b1 x0 x1 y0 y1 cx cy : ℝ)
    (hN : (b0 - a0) ^ 2 + (b1 - a1) ^ 2 ≠ 0)
    (h1 : (y0 - a0) ^ 2 + (y1 - a1) ^ 2 = (x0 - a0) ^ 2 + (x1 - a1) ^ 2)
    (h2 : (y0 - b0) ^ 2 + (y1 - b1) ^ 2 = (x0 - b0) ^ 2 + (x1 - b1) ^ 2)
    (hcx : cx = (x0 - a0) * (b1 - a1) - (x1 - a1) * (b0 - a0))
    (hcy : cy = (y0 - a0) * (b1 - a1) - (y1 - a1) * (b0 - a0)) :
    cy ^ 2 = cx ^ 2 ∧ (cy = cx → y0 = x0 ∧ y1 = x1) ∧
      (cy = -cx →
        y0 = a0 + (((x0 - a0) * (b0 - a0) + (x1 - a1) * (b1 - a1)) * (b0 - a0)
          - ((x0 - a0) * (b1 - a1) - (x1 - a1) * (b0 - a0)) * (b1 - a1))
          / ((b0 - a0) ^ 2 + (b1 - a1) ^ 2) ∧
        y1 = a1 + (((x0 - a0) * (b0 - a0) + (x1 - a1) * (b1 - a1)) * (b1 - a1)
          + ((x0 - a0) * (b1 - a1) - (x1 - a1) * (b0 - a0)) * (b0 - a0))
          / ((b0 - a0) ^ 2 + (b1 - a1) ^ 2)) := by
  subst hcx hcy
  set N := (b0 - a0) ^ 2 + (b1 - a1) ^ 2 with hNdef
  have hD : (y0 - a0) * (b0 - a0) + (y1 - a1) * (b1 - a1)
      = (x0 - a0) * (b0 - a0) + (x1 - a1) * (b1 - a1) := by
    linear_combination (h1 - h2) / 2
  refine ⟨?_, ?_, ?_⟩
  · linear_combination N * h1 - ((y0 - a0) * (b0 - a0) + (y1 - a1) * (b1 - a1)
      + ((x0 - a0) * (b0 - a0) + (x1 - a1) * (b1 - a1))) * hD
  · intro hc
    constructor
    · apply mul_left_cancel₀ hN
      linear_combination (b0 - a0) * hD + (b1 - a1) * hc
    · apply mul_left_cancel₀ hN
      linear_combination (b1 - a1) * hD - (b0 - a0) * hc
  · intro hc
    constructor
    · field_simp
      linear_combination (b0 - a0) * hD + (b1 - a1) * hc
    · field_simp
      linear_combination (b1 - a1) * hD - (b0 - a0) * hc

/-- Pair algebra: if `y, y'` have the same distances to `a` and `b` as `x, x'`, and the same
distance to each other, then the products of their cross products with `b - a` agree. -/
private lemma pair_algebra (a0 a1 b0 b1 x0 x1 y0 y1 x0' x1' y0' y1' cx cy cx' cy' : ℝ)
    (h1 : (y0 - a0) ^ 2 + (y1 - a1) ^ 2 = (x0 - a0) ^ 2 + (x1 - a1) ^ 2)
    (h2 : (y0 - b0) ^ 2 + (y1 - b1) ^ 2 = (x0 - b0) ^ 2 + (x1 - b1) ^ 2)
    (h1' : (y0' - a0) ^ 2 + (y1' - a1) ^ 2 = (x0' - a0) ^ 2 + (x1' - a1) ^ 2)
    (h2' : (y0' - b0) ^ 2 + (y1' - b1) ^ 2 = (x0' - b0) ^ 2 + (x1' - b1) ^ 2)
    (h3 : (y0 - y0') ^ 2 + (y1 - y1') ^ 2 = (x0 - x0') ^ 2 + (x1 - x1') ^ 2)
    (hcx : cx = (x0 - a0) * (b1 - a1) - (x1 - a1) * (b0 - a0))
    (hcy : cy = (y0 - a0) * (b1 - a1) - (y1 - a1) * (b0 - a0))
    (hcx' : cx' = (x0' - a0) * (b1 - a1) - (x1' - a1) * (b0 - a0))
    (hcy' : cy' = (y0' - a0) * (b1 - a1) - (y1' - a1) * (b0 - a0)) :
    cy * cy' = cx * cx' := by
  subst hcx hcy hcx' hcy'
  have hD : (y0 - a0) * (b0 - a0) + (y1 - a1) * (b1 - a1)
      = (x0 - a0) * (b0 - a0) + (x1 - a1) * (b1 - a1) := by
    linear_combination (h1 - h2) / 2
  have hD' : (y0' - a0) * (b0 - a0) + (y1' - a1) * (b1 - a1)
      = (x0' - a0) * (b0 - a0) + (x1' - a1) * (b1 - a1) := by
    linear_combination (h1' - h2') / 2
  have hI : (y0 - a0) * (y0' - a0) + (y1 - a1) * (y1' - a1)
      = (x0 - a0) * (x0' - a0) + (x1 - a1) * (x1' - a1) := by
    linear_combination (h1 + h1' - h3) / 2
  linear_combination ((b0 - a0) ^ 2 + (b1 - a1) ^ 2) * hI
    - ((y0' - a0) * (b0 - a0) + (y1' - a1) * (b1 - a1)) * hD
    - ((x0 - a0) * (b0 - a0) + (x1 - a1) * (b1 - a1)) * hD'

/-- A distance-preserving self-map of the plane that fixes two distinct points `a` and `b` is the
identity or the reflection in the line `ab`. -/
theorem eq_or_eq_lineReflection_of_isometry {h : ℝ² → ℝ²}
    (hd : ∀ x y, dist (h x) (h y) = dist x y) {a b : ℝ²} (hab : a ≠ b)
    (ha : h a = a) (hb : h b = b) :
    (∀ x, h x = x) ∨ ∀ x, h x = lineReflection a b x := by
  have hN : (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 ≠ 0 := by
    rw [← dist_sq_eq]
    exact pow_ne_zero 2 (dist_ne_zero.mpr hab.symm)
  have sq (x c : ℝ²) (hc : h c = c) :
      (h x 0 - c 0) ^ 2 + (h x 1 - c 1) ^ 2 = (x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2 := by
    rw [← dist_sq_eq, ← dist_sq_eq, ← hd x c, hc]
  have P (x : ℝ²) := pointwise_algebra (a 0) (a 1) (b 0) (b 1) (x 0) (x 1) (h x 0) (h x 1)
    (cross a b x) (cross a b (h x)) hN (sq x a ha) (sq x b hb) rfl rfl
  have Q (x y : ℝ²) := pair_algebra (a 0) (a 1) (b 0) (b 1) (x 0) (x 1) (h x 0) (h x 1)
    (y 0) (y 1) (h y 0) (h y 1) (cross a b x) (cross a b (h x)) (cross a b y) (cross a b (h y))
    (sq x a ha) (sq x b hb) (sq y a ha) (sq y b hb)
    (by rw [← dist_sq_eq, ← dist_sq_eq, hd]) rfl rfl rfl rfl
  by_cases hall : ∀ x, h x = x
  · exact Or.inl hall
  right
  obtain ⟨x₀, hx₀⟩ := not_forall.mp hall
  have hne : cross a b (h x₀) ≠ cross a b x₀ := fun he =>
    hx₀ (eq_of_coord_eq ((P x₀).2.1 he).1 ((P x₀).2.1 he).2)
  have hneg : cross a b (h x₀) = -cross a b x₀ :=
    (sq_eq_sq_iff_eq_or_eq_neg.mp (P x₀).1).resolve_left hne
  have hc0 : cross a b x₀ ≠ 0 := by
    intro h0
    apply hne
    rw [hneg, h0, neg_zero]
  intro y
  have hy : cross a b (h y) = -cross a b y := by
    apply mul_right_cancel₀ hc0
    linear_combination -(Q y x₀) + cross a b (h y) * hneg
  obtain ⟨e0, e1⟩ := (P y).2.2 hy
  apply eq_of_coord_eq
  · rw [e0]
    simp [lineReflection]
  · rw [e1]
    simp [lineReflection]

/-- Two similarities of the plane that agree at two distinct points `a` and `b` map any set
either to the same image or one of them maps it to the image of its reflection in `ab`. -/
theorem image_eq_or_eq_of_agree (f g : ℝ² ≃ᵈ ℝ²) {a b : ℝ²} (hab : a ≠ b)
    (ha : g a = f a) (hb : g b = f b) (S : Set ℝ²) :
    g '' S = f '' S ∨ g '' S = f '' (lineReflection a b '' S) := by
  have hdab : 0 < dist a b := dist_pos.mpr hab
  have hr : (Dilation.ratio g : ℝ) = Dilation.ratio f := by
    have e1 := Dilation.dist_eq g a b
    rw [ha, hb, Dilation.dist_eq f a b] at e1
    exact (mul_right_cancel₀ hdab.ne' e1).symm
  have hfpos : (0 : ℝ) < Dilation.ratio f := by exact_mod_cast Dilation.ratio_pos f
  have hd : ∀ x y, dist (f.symm (g x)) (f.symm (g y)) = dist x y := by
    intro x y
    apply mul_left_cancel₀ hfpos.ne'
    rw [← Dilation.dist_eq f, f.apply_symm_apply, f.apply_symm_apply, Dilation.dist_eq g, hr]
  have hfa : f.symm (g a) = a := by rw [ha, f.symm_apply_apply]
  have hfb : f.symm (g b) = b := by rw [hb, f.symm_apply_apply]
  have back (y x : ℝ²) (h : f.symm (g x) = y) : g x = f y := by
    rw [← h, f.apply_symm_apply]
  rcases eq_or_eq_lineReflection_of_isometry hd hab hfa hfb with h | h
  · exact Or.inl (Set.image_congr fun x _ => back _ x (h x))
  · right
    rw [Set.image_image]
    exact Set.image_congr fun x _ => back _ x (h x)

/-- **At most `2|B|(|B|-1)` subsets of a finite planar set `B` are similar to a given `A`** with
`|A| ≥ 2`. Reflections are counted: the bound allows two similar copies for each ordered pair of
distinct points of `B`. -/
theorem card_similar_subsets_le (A B : Finset ℝ²) (hA : 2 ≤ A.card)
    [DecidablePred fun C => DilationEquivSimilar A C] :
    (B.powerset.filter (fun C => DilationEquivSimilar A C)).card
      ≤ 2 * B.card * (B.card - 1) := by
  classical
  obtain ⟨a₁, ha₁, a₂, ha₂, hne⟩ := Finset.one_lt_card.mp hA
  set S := B.powerset.filter (fun C => DilationEquivSimilar A C) with hS
  let F : Finset ℝ² → (ℝ² ≃ᵈ ℝ²) := fun C =>
    if h : DilationEquivSimilar A C then h.choose else DilationEquiv.refl ℝ²
  have hF : ∀ C, DilationEquivSimilar A C → F C '' A = C := by
    intro C h
    simp only [F, dif_pos h]
    exact h.choose_spec
  have mem : ∀ C ∈ S, ∀ x ∈ A, F C x ∈ B := by
    intro C hC x hx
    obtain ⟨hCB, hsim⟩ := Finset.mem_filter.mp hC
    have hx' : F C x ∈ (C : Set ℝ²) := hF C hsim ▸ Set.mem_image_of_mem _ hx
    exact Finset.mem_powerset.mp hCB hx'
  let φ : Finset ℝ² → ℝ² × ℝ² := fun C => (F C a₁, F C a₂)
  have maps : ∀ C ∈ S, φ C ∈ B.offDiag := fun C hC =>
    Finset.mem_offDiag.mpr ⟨mem C hC a₁ ha₁, mem C hC a₂ ha₂, (F C).injective.ne hne⟩
  have fib : ∀ p ∈ B.offDiag, (S.filter fun C => φ C = p).card ≤ 2 := by
    intro p _
    rcases (S.filter fun C => φ C = p).eq_empty_or_nonempty with hemp | ⟨C₀, hC₀⟩
    · rw [hemp, Finset.card_empty]
      exact Nat.zero_le 2
    obtain ⟨-, hφ₀⟩ := Finset.mem_filter.mp hC₀
    calc (S.filter fun C => φ C = p).card
        ≤ ({F C₀ '' A, F C₀ '' (lineReflection a₁ a₂ '' A)} : Finset (Set ℝ²)).card := by
          apply Finset.card_le_card_of_injOn (fun C : Finset ℝ² => (C : Set ℝ²))
          · intro C hC
            obtain ⟨hCS, hφ⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hC)
            have e1 : F C a₁ = F C₀ a₁ := congrArg Prod.fst (hφ.trans hφ₀.symm)
            have e2 : F C a₂ = F C₀ a₂ := congrArg Prod.snd (hφ.trans hφ₀.symm)
            have hsim := (Finset.mem_filter.mp hCS).2
            rcases image_eq_or_eq_of_agree (F C₀) (F C) hne e1 e2 A with h | h
            · rw [hF C hsim] at h
              simp [h]
            · rw [hF C hsim] at h
              simp [h]
          · intro C _ D _ h
            exact Finset.coe_injective h
      _ ≤ 2 := Finset.card_le_two
  have key := Finset.card_le_mul_card_image_of_maps_to maps 2 fib
  rw [Finset.offDiag_card] at key
  calc S.card ≤ 2 * (B.card * B.card - B.card) := key
    _ = 2 * B.card * (B.card - 1) := by rw [mul_assoc, Nat.mul_sub_one]

end ErdosSwarm.Erdos91

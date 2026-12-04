import ErdosSwarm.Erdos588Uniform

/-!
# Erdős #588: the acnodal cubic `(1 + t², t (1 + t²))`

Part (a) of the plan for the sharp bound `f₃(n) ≥ (n² - 3n)/6` (Sylvester; Burr–Grünbaum–Sloane).
The curve `y² = x² (x - 1)` has the isolated point `(0, 0)`; its other real points are
`P(t) = (1 + t², t (1 + t²))`, `t = y / x`. For `a ≠ b`,

`P(x)` lies on the line through `P(a)` and `P(b)`  ⟺  `(x - a) (x - b) (a b + a x + b x - 1) = 0`

(`acnodalPoint_mem_line_iff`). With `t = tan θ` the last factor says `θ_a + θ_b + θ_x ≡ π/2`
modulo `π`, which is what makes equally spaced angles give many three-point lines; that step is
not in this file.

Consequences proved here, for an arbitrary parameter set `T : Set ℝ`:

* `acnodalPoint_injective`;
* `acnodal_nonCollinearFor`: no four points of `acnodalPoint '' T` are collinear;
* `acnodal_line_mem_linesWithPointsFor`: if `a, b, c ∈ T` are pairwise distinct and
  `a b + a c + b c = 1`, the line through `P(a)`, `P(b)` contains exactly three points of
  `acnodalPoint '' T`.

These are supporting lemmas; nothing about `f₃` is proved in this file.
-/

open EuclideanGeometry

namespace ErdosSwarm.Erdos588

/-- The point `(1 + t², t (1 + t²))` of the acnodal cubic `y² = x² (x - 1)`. -/
noncomputable def acnodalPoint (t : ℝ) : ℝ² := !₂[1 + t ^ 2, t * (1 + t ^ 2)]

@[simp] theorem acnodalPoint_apply_zero (t : ℝ) : acnodalPoint t 0 = 1 + t ^ 2 := rfl

@[simp] theorem acnodalPoint_apply_one (t : ℝ) : acnodalPoint t 1 = t * (1 + t ^ 2) := rfl

/-- The parametrisation is injective: `t = y / x` and `x = 1 + t² > 0`. -/
theorem acnodalPoint_injective : Function.Injective acnodalPoint := fun s t h ↦ by
  have h0 : 1 + s ^ 2 = 1 + t ^ 2 := by simpa using congrArg (fun p : ℝ² ↦ p 0) h
  have h1 : s * (1 + s ^ 2) = t * (1 + t ^ 2) := by simpa using congrArg (fun p : ℝ² ↦ p 1) h
  rw [← h0] at h1
  exact mul_right_cancel₀ (by positivity) h1

/-- If `a b + a x + b x = 1` for real numbers then `a + b ≠ 0` (otherwise `-a² = 1`). -/
theorem add_ne_zero_of_acnodal {a b x : ℝ} (h : a * b + a * x + b * x = 1) : a + b ≠ 0 := by
  intro hab
  have hb : b = -a := by linarith
  subst hb
  nlinarith [sq_nonneg a]

/-- **Collinearity on the acnodal cubic.** For `a ≠ b`, the point with parameter `x` lies on the
line through the points with parameters `a` and `b` exactly when `x = a`, `x = b` or
`a b + a x + b x = 1`. -/
theorem acnodalPoint_mem_line_iff {a b x : ℝ} (hab : a ≠ b) :
    acnodalPoint x ∈ line[ℝ, acnodalPoint a, acnodalPoint b] ↔
      x = a ∨ x = b ∨ a * b + a * x + b * x = 1 := by
  constructor
  · intro hmem
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hmem
    obtain ⟨r, hr⟩ := hmem
    have h0 : r * (1 + b ^ 2 - (1 + a ^ 2)) + (1 + a ^ 2) = 1 + x ^ 2 := by
      simpa [AffineMap.lineMap_apply] using congrArg (fun p : ℝ² ↦ p 0) hr
    have h1 : r * (b * (1 + b ^ 2) - a * (1 + a ^ 2)) + a * (1 + a ^ 2) = x * (1 + x ^ 2) := by
      simpa [AffineMap.lineMap_apply] using congrArg (fun p : ℝ² ↦ p 1) hr
    have h : (x - a) * ((x - b) * (a * b + a * x + b * x - 1)) = 0 := by
      linear_combination (a ^ 2 + a * b + b ^ 2 + 1) * h0 - (a + b) * h1
    rcases mul_eq_zero.1 h with h | h
    · exact Or.inl (sub_eq_zero.1 h)
    · rcases mul_eq_zero.1 h with h | h
      · exact Or.inr (Or.inl (sub_eq_zero.1 h))
      · exact Or.inr (Or.inr (sub_eq_zero.1 h))
  · rintro (rfl | rfl | h)
    · exact left_mem_affineSpan_pair _ _ _
    · exact right_mem_affineSpan_pair _ _ _
    · have hsum : a + b ≠ 0 := add_ne_zero_of_acnodal h
      have hden : b ^ 2 - a ^ 2 ≠ 0 := by
        rw [show b ^ 2 - a ^ 2 = (b - a) * (a + b) by ring]
        exact mul_ne_zero (sub_ne_zero.2 hab.symm) hsum
      rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
      obtain ⟨r, hr⟩ : ∃ r : ℝ, r * (b ^ 2 - a ^ 2) = x ^ 2 - a ^ 2 :=
        ⟨(x ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2), div_mul_cancel₀ _ hden⟩
      have key : (a + b) * (r * (b * (1 + b ^ 2) - a * (1 + a ^ 2)) + a * (1 + a ^ 2)) =
          (a + b) * (x * (1 + x ^ 2)) := by
        linear_combination (a ^ 2 + a * b + b ^ 2 + 1) * hr - (x - a) * (x - b) * h
      have h1 := mul_left_cancel₀ hsum key
      refine ⟨r, ?_⟩
      ext i
      fin_cases i
      · simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Fin.zero_eta,
          PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, acnodalPoint_apply_zero, smul_eq_mul]
        linear_combination hr
      · simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Fin.mk_one,
          PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, acnodalPoint_apply_one, smul_eq_mul]
        exact h1

/-- The parameter of the third point of the line through the points with parameters `a` and `b`
is determined: `a b + a x + b x = 1` and `a b + a c + b c = 1` give `x = c`. -/
theorem eq_of_acnodal {a b c x : ℝ} (hx : a * b + a * x + b * x = 1)
    (hc : a * b + a * c + b * c = 1) : x = c :=
  mul_left_cancel₀ (add_ne_zero_of_acnodal hc) (by linear_combination hx - hc)

/-- **No four points of the acnodal cubic are collinear**, for any set of parameters. -/
theorem acnodal_nonCollinearFor (T : Set ℝ) : NonCollinearFor 4 (acnodalPoint '' T) := by
  intro A hA hfin hcard hcol
  obtain ⟨p, q, hp, hq, hpq⟩ := (Set.one_lt_ncard_iff hfin).1 (by omega)
  obtain ⟨a, -, rfl⟩ := hA hp
  obtain ⟨b, -, rfl⟩ := hA hq
  have hab : a ≠ b := fun h ↦ hpq (by rw [h])
  have hsub : A ⊆ ({acnodalPoint a, acnodalPoint b,
      acnodalPoint ((1 - a * b) / (a + b))} : Finset ℝ²) := by
    intro r hr
    obtain ⟨c, -, rfl⟩ := hA hr
    rcases (acnodalPoint_mem_line_iff hab).1
      (hcol.mem_affineSpan_of_mem_of_ne hp hq hr hpq) with h | h | h
    · simp [h]
    · simp [h]
    · have hsum : a + b ≠ 0 := add_ne_zero_of_acnodal h
      have hc : c = (1 - a * b) / (a + b) := by
        rw [eq_div_iff hsum]
        linear_combination h
      simp [hc]
  have h3 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at h3
  have := Finset.card_le_three (a := acnodalPoint a) (b := acnodalPoint b)
    (c := acnodalPoint ((1 - a * b) / (a + b)))
  omega

/-- The three points of such a line, as a set: for pairwise distinct `a, b, c ∈ T` with
`a b + a c + b c = 1`, the line through the points with parameters `a` and `b` meets
`acnodalPoint '' T` exactly in the points with parameters `a`, `b`, `c`. -/
theorem acnodal_line_inter_image {T : Set ℝ} {a b c : ℝ} (ha : a ∈ T) (hb : b ∈ T)
    (hc : c ∈ T) (hab : a ≠ b) (h : a * b + a * c + b * c = 1) :
    (line[ℝ, acnodalPoint a, acnodalPoint b] : Set ℝ²) ∩ acnodalPoint '' T =
      {acnodalPoint a, acnodalPoint b, acnodalPoint c} := by
  ext p
  simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hL, x, -, rfl⟩
    rcases (acnodalPoint_mem_line_iff hab).1 hL with e | e | e
    · exact Or.inl (by rw [e])
    · exact Or.inr (Or.inl (by rw [e]))
    · exact Or.inr (Or.inr (by rw [eq_of_acnodal e h]))
  · rintro (rfl | rfl | rfl)
    · exact ⟨(acnodalPoint_mem_line_iff hab).2 (Or.inl rfl), Set.mem_image_of_mem _ ha⟩
    · exact ⟨(acnodalPoint_mem_line_iff hab).2 (Or.inr (Or.inl rfl)), Set.mem_image_of_mem _ hb⟩
    · exact ⟨(acnodalPoint_mem_line_iff hab).2 (Or.inr (Or.inr h)), Set.mem_image_of_mem _ hc⟩

/-- **Three-point lines.** If `a, b, c ∈ T` are pairwise distinct and `a b + a c + b c = 1`, the
line through the points with parameters `a` and `b` contains exactly three points of
`acnodalPoint '' T` (those with parameters `a`, `b`, `c`). -/
theorem acnodal_line_mem_linesWithPointsFor {T : Set ℝ} {a b c : ℝ} (ha : a ∈ T) (hb : b ∈ T)
    (hc : c ∈ T) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (h : a * b + a * c + b * c = 1) :
    line[ℝ, acnodalPoint a, acnodalPoint b] ∈ linesWithPointsFor 3 (acnodalPoint '' T) := by
  refine ⟨⟨_, Set.mem_image_of_mem _ ha, _, Set.mem_image_of_mem _ hb,
    fun e ↦ hab (acnodalPoint_injective e), rfl⟩, ?_⟩
  rw [acnodal_line_inter_image ha hb hc hab h, Set.ncard_eq_three]
  exact ⟨_, _, _, fun e ↦ hab (acnodalPoint_injective e), fun e ↦ hac (acnodalPoint_injective e),
    fun e ↦ hbc (acnodalPoint_injective e), rfl⟩

end ErdosSwarm.Erdos588

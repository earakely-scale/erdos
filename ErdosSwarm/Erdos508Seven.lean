import FormalConjectures.ErdosProblems.«508»

/-!
# Erdős #508: the plane is 7-colourable, `χ(ℝ²) ≤ 7`

We give an explicit proper 7-colouring of the unit distance graph of the plane by a
"brick" tiling with squares (in the spirit of Székely's square-tiling variant of Isbell's
hexagon argument).

Scale by `10/7`: write `u = 10x/7`, `v = 10y/7`, so a unit distance becomes the distance
`10/7`, i.e. `Δu² + Δv² = 100/49`. Cut the plane into the unit rows `j ≤ v < j + 1`
(`j = ⌊v⌋`) and cut row `j` into the unit squares `i ≤ u - (49/20) j < i + 1`
(`i = ⌊u - (49/20) j⌋`), so row `j` is shifted right by `2.45 j`. The colour of a point is
`i mod 7`.

Suppose two points at distance `1` get the same colour. Then `Δi = 7k` for an integer `k`;
put `Δj = dj`. The floor bounds give `|Δv - dj| < 1` and `|Δu - (7k + 2.45 dj)| < 1`.
* `|dj| ≥ 3`: `|Δv| > 2`, so `Δv² > 4 > 100/49`.
* `dj = 0`, `k = 0`: both points lie in one square, `Δu² + Δv² < 2 < 100/49`.
* `dj = 0`, `k ≠ 0`: `|Δu| > 6`.
* `|dj| = 1`: `|7k ± 2.45| ≥ 2.45`, so `|Δu| > 1.45` and `Δu² > 2.1025 > 100/49`.
* `|dj| = 2`: `|7k ± 4.9| ≥ 2.1`, so `|Δu| > 1.1` and `|Δv| > 1`: `Δu² + Δv² > 2.21`.

This is a textbook fact (Isbell's bound); the Lean proof here is the swarm's own.
-/

namespace ErdosSwarm.Erdos508

open SimpleGraph

/-- The arithmetic core: two points whose scaled offsets `A = Δu`, `B = Δv` satisfy the floor
bounds of the brick tiling with column offset `7 * k` and row offset `dj` are never at scaled
distance `10/7`. -/
theorem brick_offset_ne (A B : ℝ) (k dj : ℤ)
    (hA1 : 7 * (k : ℝ) + 49 / 20 * dj - 1 < A) (hA2 : A < 7 * (k : ℝ) + 49 / 20 * dj + 1)
    (hB1 : (dj : ℝ) - 1 < B) (hB2 : B < (dj : ℝ) + 1) : A ^ 2 + B ^ 2 ≠ 100 / 49 := by
  intro h
  obtain hd | hd | hd | hd | hd | hd | hd :
      dj ≤ -3 ∨ dj = -2 ∨ dj = -1 ∨ dj = 0 ∨ dj = 1 ∨ dj = 2 ∨ 3 ≤ dj := by omega
  · have hd' : (dj : ℝ) ≤ -3 := by exact_mod_cast hd
    nlinarith [sq_nonneg A]
  all_goals first
    | (have hd' : (3 : ℝ) ≤ dj := by exact_mod_cast hd
       nlinarith [sq_nonneg A])
    | (subst hd
       obtain hk | hk | hk | hk | hk : k ≤ -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ 2 ≤ k := by omega
       · have hk' : (k : ℝ) ≤ -2 := by exact_mod_cast hk
         push_cast at hA1 hA2 hB1 hB2
         nlinarith [sq_nonneg A, sq_nonneg B]
       · subst hk
         push_cast at hA1 hA2 hB1 hB2
         nlinarith [sq_nonneg A, sq_nonneg B]
       · subst hk
         push_cast at hA1 hA2 hB1 hB2
         nlinarith [sq_nonneg A, sq_nonneg B]
       · subst hk
         push_cast at hA1 hA2 hB1 hB2
         nlinarith [sq_nonneg A, sq_nonneg B]
       · have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
         push_cast at hA1 hA2 hB1 hB2
         nlinarith [sq_nonneg A, sq_nonneg B])

/-- The row index of a point: `⌊10 y / 7⌋`. -/
noncomputable def row (p : EuclideanSpace ℝ (Fin 2)) : ℤ := ⌊10 / 7 * p 1⌋

/-- The column index of a point inside its (shifted) row: `⌊10 x / 7 - (49/20) · row⌋`. -/
noncomputable def col (p : EuclideanSpace ℝ (Fin 2)) : ℤ :=
  ⌊10 / 7 * p 0 - 49 / 20 * (row p : ℝ)⌋

/-- The brick colouring: the column index modulo `7`. -/
noncomputable def brickColor (p : EuclideanSpace ℝ (Fin 2)) : ZMod 7 := (col p : ZMod 7)

/-- Two points at distance `1` get different brick colours. -/
theorem brickColor_ne_of_dist_eq_one {p q : EuclideanSpace ℝ (Fin 2)} (h : dist p q = 1) :
    brickColor p ≠ brickColor q := by
  intro hc
  have hsum : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 = 1 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sqrt_eq_one, Real.dist_eq, Real.dist_eq,
      sq_abs, sq_abs] at h
    exact h
  have hdvd : ((7 : ℕ) : ℤ) ∣ col q - col p :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub (col p) (col q) 7).1 hc
  obtain ⟨k, hk⟩ := hdvd
  have hrp1 := Int.floor_le (10 / 7 * p 1)
  have hrp2 := Int.lt_floor_add_one (10 / 7 * p 1)
  have hrq1 := Int.floor_le (10 / 7 * q 1)
  have hrq2 := Int.lt_floor_add_one (10 / 7 * q 1)
  have hcp1 := Int.floor_le (10 / 7 * p 0 - 49 / 20 * (row p : ℝ))
  have hcp2 := Int.lt_floor_add_one (10 / 7 * p 0 - 49 / 20 * (row p : ℝ))
  have hcq1 := Int.floor_le (10 / 7 * q 0 - 49 / 20 * (row q : ℝ))
  have hcq2 := Int.lt_floor_add_one (10 / 7 * q 0 - 49 / 20 * (row q : ℝ))
  have hk' : (col q : ℝ) - col p = 7 * k := by exact_mod_cast hk
  have hdj : ((row q - row p : ℤ) : ℝ) = (row q : ℝ) - row p := by push_cast; ring
  apply brick_offset_ne (10 / 7 * q 0 - 10 / 7 * p 0) (10 / 7 * q 1 - 10 / 7 * p 1) k
    (row q - row p)
  · rw [hdj]; unfold col row at *; linarith
  · rw [hdj]; unfold col row at *; linarith
  · rw [hdj]; unfold row at *; linarith
  · rw [hdj]; unfold row at *; linarith
  · nlinarith [hsum]

/-- The brick colouring as a proper colouring of the unit distance graph of the plane. -/
noncomputable def brickColoring :
    (UnitDistancePlaneGraph (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))).Coloring (ZMod 7) :=
  Coloring.mk (fun p => brickColor p.1) fun {_ _} hadj =>
    brickColor_ne_of_dist_eq_one (by rw [← Subtype.dist_eq]; exact hadj)

/-- **Isbell's bound.** The unit distance graph of the plane is 7-colourable. -/
theorem colorable_seven :
    (UnitDistancePlaneGraph (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))).Colorable 7 := by
  simpa [ZMod.card] using brickColoring.colorable

/-- **Isbell's bound.** `χ(ℝ²) ≤ 7`, in the statement of FC `Erdos508.HadwigerNelsonAtMostSeven`. -/
theorem hadwigerNelson_le_seven :
    (UnitDistancePlaneGraph (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))).chromaticNumber ≤ 7 :=
  colorable_seven.chromaticNumber_le

end ErdosSwarm.Erdos508

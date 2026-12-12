import FormalConjectures.ErdosProblems.«97»

/-!
# Erdős #97: Danzer's convex 9-gon with three equidistant vertices from each vertex

Formal Conjectures states `erdos_97.variants.three_equidistant`: some nonempty convex-independent
finite set of points of the plane has, at each of its points, at least 3 other points at a common
positive distance (the distance may depend on the point). The upstream statement lists Danzer's
nine points `A₁, A₂, A₃, B₁, B₂, B₃, C₁, C₂, C₃`; we use exactly these points.

Every point has the form `(a √3, b)` with `a, b ∈ ℚ`, so the squared distance between two of them
is the rational number `3 (a - a')² + (b - b')²`. Around each vertex three others lie at squared
distance `12` (for the `A`s), `259428/10927` (for the `B`s) or `379164/18529` (for the `C`s).

For convex independence we give, for each vertex `i`, a linear functional
`x ↦ u_i √3 x₀ + v_i x₁` (with `u_i, v_i ∈ ℚ`) that is strictly larger at `i` than at the other
eight points. Its value at `(a √3, b)` is the rational number `3 u_i a + v_i b`. The open
half-plane below the value at `i` is convex and contains the other eight points, so it contains
their convex hull, which therefore misses vertex `i`. The functional at `i` is normal to the
chord joining the two neighbours of `i` in the cyclic order `A₁ B₁ C₁ A₂ B₂ C₂ A₃ B₃ C₃`.
-/

namespace ErdosSwarm.Erdos97

open EuclideanGeometry _root_.Erdos97

/-- First coordinates divided by `√3`, in the order `A₁ A₂ A₃ B₁ B₂ B₃ C₁ C₂ C₃`. -/
def ax : Fin 9 → ℚ :=
  ![-1, 1, 0, -8991 / 10927, 17747 / 10927, -8756 / 10927,
    -10753 / 18529, 27709 / 18529, -16956 / 18529]

/-- Second coordinates, in the order `A₁ A₂ A₃ B₁ B₂ B₃ C₁ C₂ C₃`. -/
def ay : Fin 9 → ℚ :=
  ![-1, -1, 2, -26503 / 10927, -235 / 10927, 26738 / 10927,
    -44665 / 18529, 6203 / 18529, 38462 / 18529]

/-- Danzer's nine points `(ax i · √3, ay i)`. -/
noncomputable def pt (i : Fin 9) : ℝ² := !₂[(ax i : ℝ) * √3, (ay i : ℝ)]

/-- The nine points as a finite set. -/
noncomputable def D : Finset ℝ² := Finset.univ.image pt

/-- The squared distance between `pt i` and `pt j`, as a rational number. -/
def d2 (i j : Fin 9) : ℚ := 3 * (ax i - ax j) ^ 2 + (ay i - ay j) ^ 2

/-- The common squared distance at each vertex. -/
def rad : Fin 9 → ℚ :=
  ![12, 12, 12, 259428 / 10927, 259428 / 10927, 259428 / 10927,
    379164 / 18529, 379164 / 18529, 379164 / 18529]

/-- The three vertices at squared distance `rad i` from vertex `i`. -/
def nbr : Fin 9 → Finset (Fin 9) :=
  ![{1, 2, 5}, {0, 2, 3}, {0, 1, 4}, {4, 5, 7}, {3, 5, 8}, {3, 4, 6},
    {2, 7, 8}, {0, 6, 8}, {1, 6, 7}]

/-- First coefficients (times `√3`) of the separating functionals. -/
def cu : Fin 9 → ℚ :=
  ![-130192623, 69100020, 61092603, -26136, 24732, 1404, 15576, 22089, -37665]

/-- Second coefficients of the separating functionals. -/
def cv : Fin 9 → ℚ :=
  ![-8007417, -191285226, 199292643, -23328, -27540, 50868, -59754, 53241, 6513]

/-- The value of the `i`-th separating functional at `pt j`. -/
def val (i j : Fin 9) : ℚ := 3 * cu i * ax j + cv i * ay j

theorem sqrt3_mul_self : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)

theorem sqrt3_ne_zero : √3 ≠ 0 := by positivity

theorem ax_injective : Function.Injective ax := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; norm_num [ax] at h)

theorem pt_injective : Function.Injective pt := by
  intro i j h
  have h0 := congrArg (fun p : ℝ² => p 0) h
  simp only [pt] at h0
  simp only [Matrix.cons_val_zero] at h0
  have : (ax i : ℝ) = ax j := mul_right_cancel₀ sqrt3_ne_zero h0
  exact ax_injective (by exact_mod_cast this)

theorem dist_pt (i j : Fin 9) : dist (pt i) (pt j) = √((d2 i j : ℚ) : ℝ) := by
  rw [EuclideanSpace.dist_eq]
  congr 1
  simp only [pt, Fin.sum_univ_two, Real.dist_eq, sq_abs, d2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  have h3 := sqrt3_mul_self
  linear_combination (↑(ax i) - ↑(ax j) : ℝ) ^ 2 * h3

theorem d2_nbr : ∀ i, ∀ j ∈ nbr i, d2 i j = rad i := by
  intro i j hj
  fin_cases i <;> fin_cases j <;>
    first | (exfalso; revert hj; decide) | norm_num [d2, ax, ay, rad]

theorem card_nbr (i : Fin 9) : (nbr i).card = 3 := by
  fin_cases i <;> rfl

theorem rad_pos (i : Fin 9) : 0 < rad i := by
  fin_cases i <;> norm_num [rad]

theorem val_lt : ∀ i j, j ≠ i → val i j < val i i := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [val, cu, cv, ax, ay]

/-- The separating functional at vertex `i`. -/
noncomputable def L (i : Fin 9) (x : ℝ²) : ℝ := (cu i : ℝ) * √3 * x 0 + (cv i : ℝ) * x 1

theorem L_pt (i j : Fin 9) : L i (pt j) = ((val i j : ℚ) : ℝ) := by
  simp only [L, pt, val]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  linear_combination (↑(cu i) * ↑(ax j) : ℝ) * sqrt3_mul_self

theorem convex_L_lt (i : Fin 9) (r : ℝ) : Convex ℝ {x : ℝ² | L i x < r} := by
  refine convex_halfSpace_lt ?_ r
  constructor
  · intro x y
    simp only [L, PiLp.add_apply]
    ring
  · intro c x
    simp only [L, PiLp.smul_apply, smul_eq_mul]
    ring

theorem convexIndep_D : ConvexIndep (D : Set ℝ²) := by
  intro a ha hmem
  simp only [D, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at ha
  obtain ⟨i, rfl⟩ := ha
  have hsub : (D : Set ℝ²) \ {pt i} ⊆ {x : ℝ² | L i x < L i (pt i)} := by
    rintro x ⟨hx, hne⟩
    simp only [D, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx
    obtain ⟨j, rfl⟩ := hx
    have hji : j ≠ i := fun h => hne (by rw [h]; rfl)
    show L i (pt j) < L i (pt i)
    rw [L_pt, L_pt]
    exact_mod_cast val_lt i j hji
  exact lt_irrefl _
    (show L i (pt i) < L i (pt i) from convexHull_min hsub (convex_L_lt i _) hmem)

theorem equidistant_D : HasNEquidistantProperty 3 D := by
  intro p hp
  simp only [D, Finset.mem_image, Finset.mem_univ, true_and] at hp
  obtain ⟨i, rfl⟩ := hp
  refine ⟨√((rad i : ℚ) : ℝ), Real.sqrt_pos.2 (by exact_mod_cast rad_pos i), ?_⟩
  have hsub : (nbr i).image pt ⊆ D.filter fun q => dist (pt i) q = √((rad i : ℚ) : ℝ) := by
    intro q hq
    simp only [Finset.mem_image] at hq
    obtain ⟨j, hj, rfl⟩ := hq
    simp only [Finset.mem_filter, D, Finset.mem_image, Finset.mem_univ, true_and,
      exists_apply_eq_apply, dist_pt, d2_nbr i j hj]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ pt_injective, card_nbr] at hcard
  exact hcard

theorem D_nonempty : D.Nonempty := ⟨pt 0, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

/-- **Erdős #97, Danzer's construction.** A convex 9-gon in which every vertex has three other
vertices at a common distance from it. -/
theorem three_equidistant : type_of% @_root_.Erdos97.erdos_97.variants.three_equidistant :=
  ⟨D, D_nonempty, convexIndep_D, equidistant_D⟩

end ErdosSwarm.Erdos97

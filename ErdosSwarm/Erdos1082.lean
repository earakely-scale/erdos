import FormalConjectures.ErdosProblems.«1082»

/-!
# Erdős Problem 1082 (ii): eight points with only three distances from each

Formal Conjectures states `erdos_1082.parts.ii`: it is not true that every finite nonempty set
`A ⊆ ℝ²` with no three points on a line has a point from which there are at least `⌊|A|/2⌋`
distinct distances. FC credits an eight-point counterexample to Harborth.

We use the square `(±2, 0), (0, ±2)` together with the turned square `(±c, ±c)`,
`c = 1 + √3`. With `s = √3` every coordinate is `a + b s` for integers `a`, `b`, stored in the
tables `XA`, `XB`, `YA`, `YB`.

* Distances (`dist_P`): `dist (P j) (P i) = √(UZ j i + VZ j i · s)` for integers `UZ`, `VZ`.
  From each point the pair `(UZ j i, VZ j i)` takes three values, so each point sees at most
  three distances (checked by `decide +kernel`), while `⌊8/2⌋ = 4`. The values are
  `{(8,0), (16,0), (16,8)}` on the first square and `{(8,0), (16,8), (32,16)}` on the second.
* No three collinear (`collinear_cross`): three collinear points have zero cross product. Here
  the cross product is `CU + CV · s` for integers `CU`, `CV`; it vanishes only if
  `CU² = 3 CV²`, which fails for every triple of distinct indices.
-/

namespace ErdosSwarm.Erdos1082

open _root_.Erdos1082 EuclideanGeometry

noncomputable section

/-- Integer parts of the first coordinates. -/
def XA : Fin 8 → ℤ := ![2, 0, -2, 0, 1, -1, -1, 1]

/-- `√3`-parts of the first coordinates. -/
def XB : Fin 8 → ℤ := ![0, 0, 0, 0, 1, -1, -1, 1]

/-- Integer parts of the second coordinates. -/
def YA : Fin 8 → ℤ := ![0, 2, 0, -2, 1, 1, -1, -1]

/-- `√3`-parts of the second coordinates. -/
def YB : Fin 8 → ℤ := ![0, 0, 0, 0, 1, 1, -1, -1]

/-- The eight points: `P i = (XA i + XB i √3, YA i + YB i √3)`. -/
def P (i : Fin 8) : ℝ² := !₂[(XA i : ℝ) + XB i * √3, (YA i : ℝ) + YB i * √3]

/-- Integer part of the squared distance between `P j` and `P i`. -/
def UZ (j i : Fin 8) : ℤ :=
  (XA j - XA i) ^ 2 + 3 * (XB j - XB i) ^ 2 + (YA j - YA i) ^ 2 + 3 * (YB j - YB i) ^ 2

/-- `√3`-part of the squared distance between `P j` and `P i`. -/
def VZ (j i : Fin 8) : ℤ :=
  2 * ((XA j - XA i) * (XB j - XB i) + (YA j - YA i) * (YB j - YB i))

/-- Integer part of the cross product of `P j - P i` and `P k - P i`. -/
def CU (i j k : Fin 8) : ℤ :=
  ((XA j - XA i) * (YA k - YA i) + 3 * (XB j - XB i) * (YB k - YB i))
  - ((XA k - XA i) * (YA j - YA i) + 3 * (XB k - XB i) * (YB j - YB i))

/-- `√3`-part of the cross product of `P j - P i` and `P k - P i`. -/
def CV (i j k : Fin 8) : ℤ :=
  ((XA j - XA i) * (YB k - YB i) + (XB j - XB i) * (YA k - YA i))
  - ((XA k - XA i) * (YB j - YB i) + (XB k - XB i) * (YA j - YA i))

/-- From each point, the squared distances to the other seven take at most three values. -/
lemma three_values : ∀ i : Fin 8,
    ((Finset.univ.erase i).image fun j => (UZ j i, VZ j i)).card ≤ 3 := by
  decide +kernel

/-- Distinct indices give distinct points: some coordinate difference `a + b √3` has
`a² ≠ 3 b²`. -/
lemma coord_ne : ∀ i j : Fin 8, i ≠ j →
    (XA j - XA i) ^ 2 ≠ 3 * (XB j - XB i) ^ 2 ∨ (YA j - YA i) ^ 2 ≠ 3 * (YB j - YB i) ^ 2 := by
  decide +kernel

/-- No three of the points are collinear: `CU + CV · √3` is never zero. -/
lemma cross_ne : ∀ i j k : Fin 8, i ≠ j → j ≠ k → i ≠ k → CU i j k ^ 2 ≠ 3 * CV i j k ^ 2 := by
  decide +kernel

lemma sqrt3_sq : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)

lemma P0 (i : Fin 8) : P i 0 = (XA i : ℝ) + XB i * √3 := by simp [P]

lemma P1 (i : Fin 8) : P i 1 = (YA i : ℝ) + YB i * √3 := by simp [P]

lemma dist_P (j i : Fin 8) : dist (P j) (P i) = √((UZ j i : ℝ) + VZ j i * √3) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs,
    P0, P0, P1, P1]
  congr 1
  simp only [UZ, VZ]
  push_cast
  linear_combination ((XB j - XB i : ℝ) ^ 2 + (YB j - YB i : ℝ) ^ 2) * sqrt3_sq

/-- `a + b √3 = 0` forces `a² = 3 b²`. -/
lemma sq_eq_of_sqrt3 {a b : ℤ} (h : (a : ℝ) + b * √3 = 0) : a ^ 2 = 3 * b ^ 2 := by
  have e : (a : ℝ) = -(b * √3) := by linarith
  have e2 : ((a ^ 2 : ℤ) : ℝ) = ((3 * b ^ 2 : ℤ) : ℝ) := by
    push_cast; rw [e]; linear_combination (b : ℝ) ^ 2 * sqrt3_sq
  exact_mod_cast e2

lemma P_injective : Function.Injective P := by
  intro j i h
  by_contra hne
  have h0 := congrArg (· 0) h
  have h1 := congrArg (· 1) h
  simp only [P0] at h0
  simp only [P1] at h1
  have ex : (((XA j - XA i : ℤ)) : ℝ) + ((XB j - XB i : ℤ) : ℝ) * √3 = 0 := by
    push_cast; linarith
  have ey : (((YA j - YA i : ℤ)) : ℝ) + ((YB j - YB i : ℤ) : ℝ) * √3 = 0 := by
    push_cast; linarith
  rcases coord_ne i j (Ne.symm hne) with hx | hy
  · exact hx (sq_eq_of_sqrt3 ex)
  · exact hy (sq_eq_of_sqrt3 ey)

/-- Three collinear points of the plane have zero cross product. -/
lemma collinear_cross {p q r : ℝ²} (h : Collinear ℝ {p, q, r}) :
    (q 0 - p 0) * (r 1 - p 1) - (r 0 - p 0) * (q 1 - p 1) = 0 := by
  rw [collinear_iff_of_mem (p₀ := p) (by simp)] at h
  obtain ⟨v, hv⟩ := h
  obtain ⟨a, ha⟩ := hv q (by simp)
  obtain ⟨b, hb⟩ := hv r (by simp)
  rw [ha, hb]
  simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma not_collinear_P {i j k : Fin 8} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ¬ Collinear ℝ {P i, P j, P k} := by
  intro h
  have e := collinear_cross h
  rw [P0, P0, P0, P1, P1, P1] at e
  have e2 : ((CU i j k : ℤ) : ℝ) + ((CV i j k : ℤ) : ℝ) * √3 = 0 := by
    rw [← e]; simp only [CU, CV]; push_cast; linear_combination
      (-((XB j - XB i : ℝ) * (YB k - YB i) - (XB k - XB i) * (YB j - YB i))) * sqrt3_sq
  exact cross_ne i j k hij hjk hik (sq_eq_of_sqrt3 e2)

/-- The witness set. -/
def A : Finset ℝ² := Finset.univ.image P

lemma A_card : A.card = 8 := by
  rw [A, Finset.card_image_of_injective _ P_injective, Finset.card_univ, Fintype.card_fin]

lemma A_nonTrilinear : NonTrilinear (A : Set ℝ²) := by
  rw [A, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ hij hjk hik
  exact not_collinear_P (fun h => hij (h ▸ rfl)) (fun h => hjk (h ▸ rfl))
    (fun h => hik (h ▸ rfl))

/-- From every point of `A` there are at most three distinct distances. -/
lemma distinctDistancesFrom_le (i : Fin 8) : distinctDistancesFrom A (P i) ≤ 3 := by
  unfold distinctDistancesFrom
  refine le_trans (Finset.card_le_card (t := ((Finset.univ.erase i).image
    fun j => (UZ j i, VZ j i)).image fun uv => √((uv.1 : ℝ) + uv.2 * √3)) ?_)
    (Finset.card_image_le.trans (three_values i))
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨hyi, hyA⟩ :=
    (@Finset.mem_erase _ (fun a b => Classical.propDecidable (a = b)) _ _ _).1 hy
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hyA
  have hji : j ≠ i := fun h => hyi (h ▸ rfl)
  exact Finset.mem_image.2 ⟨(UZ j i, VZ j i),
    Finset.mem_image.2 ⟨j, Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩, rfl⟩, (dist_P j i).symm⟩

/-- **Erdős #1082 (ii)** (Harborth's eight points): FC's `erdos_1082.parts.ii`. -/
theorem erdos_1082_parts_ii :
    ¬ ∀ (A : Finset ℝ²) (_ : A.Nonempty) (_ : NonTrilinear (A : Set ℝ²)),
    ∃ (a : ℝ²) (_ : a ∈ A), A.card / 2 ≤ distinctDistancesFrom A a := by
  intro h
  obtain ⟨a, ha, hle⟩ := h A ⟨P 0, Finset.mem_image_of_mem P (Finset.mem_univ 0)⟩ A_nonTrilinear
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
  have := distinctDistancesFrom_le i
  rw [A_card] at hle
  omega

end

end ErdosSwarm.Erdos1082

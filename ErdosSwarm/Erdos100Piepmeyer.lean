import FormalConjectures.ErdosProblems.«100»

/-!
# Erdős Problem 100: nine points with separated distances and diameter below 5

Formal Conjectures states `erdos_100_piepmeyer` (attributed to Piepmeyer): some nine points of
the plane have all distinct pairwise distances at least `1` apart (`DistancesSeparated`) and
diameter `< 5`.

The configuration used here has `C₃` symmetry and lies on the six rays at multiples of `60°`.
With `s = 3/4` and `t = √3` it consists of
* radius `s` and radius `s (1 + t)` on the rays at `0°`, `120°`, `240°`;
* radius `s (2 + t)` on the rays at `60°`, `180°`, `300°`.

Writing every coordinate as `(3/8) (a + b √3)` with integers `a, b`, a kernel check
(`sq_dist_cases`) shows that the squared distance of two different points is
`(9/64) (u + w √3)` with `(u, w)` one of `(12, 0)`, `(24, 12)`, `(48, 24)`, `(84, 48)`.
So the nonzero distances are `≈ 1.299, 2.510, 3.549, 4.848`: consecutive ones differ by more
than `1`, the smallest exceeds `1`, and the largest is below `5`.
-/

namespace ErdosSwarm.Erdos100Piepmeyer

open Erdos100
open scoped EuclideanGeometry

noncomputable section

/-- Integer parts of the first coordinates (in units of `3/8`). -/
def XA : Fin 9 → ℤ := ![2, -1, -1, 2, -1, -1, 2, -4, 2]

/-- `√3`-parts of the first coordinates (in units of `3/8`). -/
def XB : Fin 9 → ℤ := ![0, 0, 0, 2, -1, -1, 1, -2, 1]

/-- Integer parts of the second coordinates (in units of `3/8`). -/
def YA : Fin 9 → ℤ := ![0, 0, 0, 0, 3, -3, 3, 0, -3]

/-- `√3`-parts of the second coordinates (in units of `3/8`). -/
def YB : Fin 9 → ℤ := ![0, 1, -1, 0, 1, -1, 2, 0, -2]

/-- The nine points: `P i = (3/8) (XA i + XB i √3, YA i + YB i √3)`. -/
def P (i : Fin 9) : ℝ² :=
  !₂[3 / 8 * ((XA i : ℝ) + XB i * √3), 3 / 8 * ((YA i : ℝ) + YB i * √3)]

/-- Integer part of `(8/3)²` times the squared distance between `P j` and `P i`. -/
def UZ (j i : Fin 9) : ℤ :=
  (XA j - XA i) ^ 2 + 3 * (XB j - XB i) ^ 2 + (YA j - YA i) ^ 2 + 3 * (YB j - YB i) ^ 2

/-- `√3`-part of `(8/3)²` times the squared distance between `P j` and `P i`. -/
def VZ (j i : Fin 9) : ℤ :=
  2 * ((XA j - XA i) * (XB j - XB i) + (YA j - YA i) * (YB j - YB i))

/-- Two different points have one of four squared distances. -/
lemma sq_dist_cases : ∀ j i : Fin 9, j ≠ i →
    (UZ j i = 12 ∧ VZ j i = 0) ∨ (UZ j i = 24 ∧ VZ j i = 12) ∨
      (UZ j i = 48 ∧ VZ j i = 24) ∨ (UZ j i = 84 ∧ VZ j i = 48) := by
  decide +kernel

lemma sqrt3_sq : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)

lemma P0 (i : Fin 9) : P i 0 = 3 / 8 * ((XA i : ℝ) + XB i * √3) := by simp [P]

lemma P1 (i : Fin 9) : P i 1 = 3 / 8 * ((YA i : ℝ) + YB i * √3) := by simp [P]

lemma dist_P (j i : Fin 9) :
    dist (P j) (P i) = √(9 / 64 * ((UZ j i : ℝ) + VZ j i * √3)) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs,
    P0, P0, P1, P1]
  congr 1
  simp only [UZ, VZ]
  push_cast
  linear_combination 9 / 64 * ((XB j - XB i : ℝ) ^ 2 + (YB j - YB i : ℝ) ^ 2) * sqrt3_sq

/-- The four nonzero distances. -/
def e1 : ℝ := √(9 / 64 * ((12 : ℝ) + 0 * √3))
/-- The second distance. -/
def e2 : ℝ := √(9 / 64 * ((24 : ℝ) + 12 * √3))
/-- The third distance. -/
def e3 : ℝ := √(9 / 64 * ((48 : ℝ) + 24 * √3))
/-- The largest distance. -/
def e4 : ℝ := √(9 / 64 * ((84 : ℝ) + 48 * √3))

lemma dist_cases (j i : Fin 9) (h : j ≠ i) :
    dist (P j) (P i) = e1 ∨ dist (P j) (P i) = e2 ∨ dist (P j) (P i) = e3 ∨
      dist (P j) (P i) = e4 := by
  rw [dist_P]
  rcases sq_dist_cases j i h with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
    simp only [hu, hv, e1, e2, e3, e4] <;> push_cast <;> simp

lemma sqrt3_gt : (1.73 : ℝ) < √3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)

lemma sqrt3_lt : √3 < (1.74 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)

lemma e1_bounds : 1.29 < e1 ∧ e1 < 1.30 := by
  have := sqrt3_gt; have := sqrt3_lt
  exact ⟨(Real.lt_sqrt (by norm_num)).2 (by nlinarith),
    (Real.sqrt_lt' (by norm_num)).2 (by nlinarith)⟩

lemma e2_bounds : 2.50 < e2 ∧ e2 < 2.52 := by
  have := sqrt3_gt; have := sqrt3_lt
  exact ⟨(Real.lt_sqrt (by norm_num)).2 (by nlinarith),
    (Real.sqrt_lt' (by norm_num)).2 (by nlinarith)⟩

lemma e3_bounds : 3.54 < e3 ∧ e3 < 3.56 := by
  have := sqrt3_gt; have := sqrt3_lt
  exact ⟨(Real.lt_sqrt (by norm_num)).2 (by nlinarith),
    (Real.sqrt_lt' (by norm_num)).2 (by nlinarith)⟩

lemma e4_bounds : 4.84 < e4 ∧ e4 < 4.86 := by
  have := sqrt3_gt; have := sqrt3_lt
  exact ⟨(Real.lt_sqrt (by norm_num)).2 (by nlinarith),
    (Real.sqrt_lt' (by norm_num)).2 (by nlinarith)⟩

/-- Every distance between two of the points is `0` or one of `e1, …, e4`. -/
lemma dist_mem (j i : Fin 9) :
    dist (P j) (P i) = 0 ∨ dist (P j) (P i) = e1 ∨ dist (P j) (P i) = e2 ∨
      dist (P j) (P i) = e3 ∨ dist (P j) (P i) = e4 := by
  by_cases h : j = i
  · left; simp [h]
  · right; exact dist_cases j i h

lemma P_injective : Function.Injective P := by
  intro j i h
  by_contra hne
  have h0 : dist (P j) (P i) = 0 := by rw [h, dist_self]
  have := e1_bounds; have := e2_bounds; have := e3_bounds; have := e4_bounds
  rcases dist_cases j i hne with h1 | h1 | h1 | h1 <;> linarith

lemma separated {a b : ℝ} (ha : a = 0 ∨ a = e1 ∨ a = e2 ∨ a = e3 ∨ a = e4)
    (hb : b = 0 ∨ b = e1 ∨ b = e2 ∨ b = e3 ∨ b = e4) (hab : a ≠ b) : |a - b| ≥ 1 := by
  have := e1_bounds; have := e2_bounds; have := e3_bounds; have := e4_bounds
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hab
    | exact le_abs.2 (Or.inl (by linarith))
    | exact le_abs.2 (Or.inr (by linarith))

/-- Piepmeyer: nine points of the plane with separated distances and diameter `< 5`. -/
theorem piepmeyer : type_of% @_root_.Erdos100.erdos_100_piepmeyer := by
  classical
  refine ⟨Finset.univ.image P, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ P_injective, Finset.card_univ, Fintype.card_fin]
  · intro p₁ q₁ p₂ q₂ hp₁ hq₁ hp₂ hq₂ hne
    obtain ⟨i₁, -, rfl⟩ := Finset.mem_image.1 hp₁
    obtain ⟨j₁, -, rfl⟩ := Finset.mem_image.1 hq₁
    obtain ⟨i₂, -, rfl⟩ := Finset.mem_image.1 hp₂
    obtain ⟨j₂, -, rfl⟩ := Finset.mem_image.1 hq₂
    exact separated (dist_mem i₁ j₁) (dist_mem i₂ j₂) hne
  · have hle : Metric.diam ((Finset.univ.image P : Finset ℝ²) : Set ℝ²) ≤ 4.86 := by
      refine Metric.diam_le_of_forall_dist_le (by norm_num) fun p hp q hq => ?_
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hp hq
      obtain ⟨j, rfl⟩ := hp
      obtain ⟨i, rfl⟩ := hq
      have := e1_bounds; have := e2_bounds; have := e3_bounds; have := e4_bounds
      rcases dist_mem j i with h | h | h | h | h <;> rw [h] <;> linarith
    linarith

/-- A necessary condition on any cutoff for the strong form of #100. Suppose every separated set
of `n ≥ N` points has diameter at least `n − 1`. Then `10 ≤ N`: for `N ≤ 9`, the nine points of
`piepmeyer` would need diameter at least `8`, but their diameter is below `5`. -/
theorem ten_le_strong_cutoff {N : ℕ}
    (h : ∀ n ≥ N, ∀ A : Finset ℝ², A.card = n → _root_.Erdos100.DistancesSeparated A →
      (n : ℝ) - 1 ≤ Metric.diam (A : Set ℝ²)) : 10 ≤ N := by
  by_contra hN
  obtain ⟨A, hcard, hsep, hdiam⟩ := piepmeyer
  have h9 := h 9 (by omega) A hcard hsep
  norm_num at h9
  linarith

end

end ErdosSwarm.Erdos100Piepmeyer

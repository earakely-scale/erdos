import FormalConjectures.ErdosProblems.«91»

/-!
# Erdős #91 (test): the unit square is optimal for `n = 4`

The unit square determines the two distances `1` and `√2`. No four points of the plane are
pairwise equidistant: with `u, v, w` the vectors from one point to the other three, all of squared
length `s` and pairwise dot products `s/2`, their Gram determinant is `s³/2`, but the Gram
determinant of three vectors in `ℝ²` vanishes, so `s = 0`. Hence every 4-point set determines at
least two distances and `minimalDistinctDistances ℝ² 4 = 2`.
-/

namespace ErdosSwarm.Erdos91

open _root_.Erdos91 EuclideanGeometry

/-- Squared Euclidean distance in `ℝ²` in coordinates. -/
lemma dist_sq_eq (p q : ℝ²) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs]

/-- The Gram determinant of three vectors in `ℝ²` vanishes. -/
lemma gram_eq_zero (u1 u2 v1 v2 w1 w2 A B C D E F : ℝ)
    (hA : A = u1 * u1 + u2 * u2) (hB : B = v1 * v1 + v2 * v2) (hC : C = w1 * w1 + w2 * w2)
    (hD : D = u1 * v1 + u2 * v2) (hE : E = v1 * w1 + v2 * w2) (hF : F = u1 * w1 + u2 * w2) :
    A * B * C + 2 * D * E * F - A * E ^ 2 - B * F ^ 2 - C * D ^ 2 = 0 := by
  subst hA hB hC hD hE hF; ring

/-- Four pairwise equidistant points of the plane (squared distance `s`) force `s = 0`. -/
lemma equidistant_four (a1 a2 b1 b2 c1 c2 e1 e2 s : ℝ)
    (hab : (a1 - b1) ^ 2 + (a2 - b2) ^ 2 = s) (hac : (a1 - c1) ^ 2 + (a2 - c2) ^ 2 = s)
    (hae : (a1 - e1) ^ 2 + (a2 - e2) ^ 2 = s) (hbc : (b1 - c1) ^ 2 + (b2 - c2) ^ 2 = s)
    (hbe : (b1 - e1) ^ 2 + (b2 - e2) ^ 2 = s) (hce : (c1 - e1) ^ 2 + (c2 - e2) ^ 2 = s) :
    s = 0 := by
  have G := gram_eq_zero (b1 - a1) (b2 - a2) (c1 - a1) (c2 - a2) (e1 - a1) (e2 - a2)
    s s s (s / 2) (s / 2) (s / 2)
    (by linear_combination -hab) (by linear_combination -hac) (by linear_combination -hae)
    (by linear_combination (-hab - hac + hbc) / 2)
    (by linear_combination (-hac - hae + hce) / 2)
    (by linear_combination (-hab - hae + hbe) / 2)
  have : s ^ 3 = 0 := by linear_combination 2 * G
  exact pow_eq_zero_iff (n := 3) (by norm_num) |>.mp this

lemma dist_mem_distanceSet {A : Finset ℝ²} {p q : ℝ²} (hp : p ∈ A) (hq : q ∈ A) (hpq : p ≠ q) :
    dist p q ∈ distanceSet A :=
  Finset.mem_image.mpr ⟨(p, q), Finset.mem_offDiag.mpr ⟨hp, hq, hpq⟩, rfl⟩

/-- Every 4-point set in the plane determines at least two distinct distances. -/
lemma two_le_distinctDistances (A : Finset ℝ²) (hA : A.card = 4) : 2 ≤ distinctDistances A := by
  by_contra hlt
  have hle : (distanceSet A).card ≤ 1 := by unfold distinctDistances at hlt; omega
  have hall := Finset.card_le_one.mp hle
  obtain ⟨a, t, hat, rfl, ht⟩ := Finset.card_eq_succ.mp hA
  obtain ⟨b, c, e, hbc, hbe, hce, rfl⟩ := Finset.card_eq_three.mp ht
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hat
  obtain ⟨hab, hac, hae⟩ := hat
  have mem : ∀ {p q : ℝ²}, p ∈ (insert a {b, c, e} : Finset ℝ²) →
      q ∈ (insert a {b, c, e} : Finset ℝ²) → p ≠ q →
      dist p q ^ 2 = dist a b ^ 2 := fun hp hq hpq => by
    rw [hall _ (dist_mem_distanceSet hp hq hpq) _
      (dist_mem_distanceSet (by simp) (by simp) hab)]
  have h1 := mem (p := a) (q := c) (by simp) (by simp) hac
  have h2 := mem (p := a) (q := e) (by simp) (by simp) hae
  have h3 := mem (p := b) (q := c) (by simp) (by simp) hbc
  have h4 := mem (p := b) (q := e) (by simp) (by simp) hbe
  have h5 := mem (p := c) (q := e) (by simp) (by simp) hce
  have h0 := equidistant_four _ _ _ _ _ _ _ _ _ (dist_sq_eq a b).symm
    ((dist_sq_eq a c).symm.trans h1) ((dist_sq_eq a e).symm.trans h2)
    ((dist_sq_eq b c).symm.trans h3) ((dist_sq_eq b e).symm.trans h4)
    ((dist_sq_eq c e).symm.trans h5)
  exact hab (dist_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h0))

lemma unitSquare_card : unitSquare.card = 4 := by
  simp [unitSquare]

lemma distanceSet_unitSquare_subset : distanceSet unitSquare ⊆ {1, Real.sqrt 2} := by
  intro d hd
  obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.mp hd
  simp only [Finset.mem_offDiag, unitSquare, Finset.mem_insert, Finset.mem_singleton] at hpq
  obtain ⟨hp, hq, hne⟩ := hpq
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hne
    | (simp only [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq]; norm_num)

lemma distinctDistances_unitSquare_le : distinctDistances unitSquare ≤ 2 :=
  (Finset.card_le_card distanceSet_unitSquare_subset).trans (Finset.card_le_two)

lemma minimalDistinctDistances_four : minimalDistinctDistances ℝ² 4 = 2 := by
  unfold minimalDistinctDistances
  apply le_antisymm
  · have h := two_le_distinctDistances _ unitSquare_card
    exact Nat.sInf_le ⟨unitSquare, unitSquare_card, le_antisymm distinctDistances_unitSquare_le h⟩
  · refine le_csInf ⟨distinctDistances unitSquare, unitSquare, unitSquare_card, rfl⟩ ?_
    rintro m ⟨A, hA, rfl⟩
    exact two_le_distinctDistances A hA

theorem unitSquare_optimal : IsOptimal unitSquare 4 := by
  unfold IsOptimal
  exact ⟨unitSquare_card, by
    rw [minimalDistinctDistances_four]
    exact le_antisymm distinctDistances_unitSquare_le
      (two_le_distinctDistances _ unitSquare_card)⟩

end ErdosSwarm.Erdos91

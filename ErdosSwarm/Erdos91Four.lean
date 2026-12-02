import ErdosSwarm.Erdos91

/-!
# Erdős #91, the solved case `n = 4`: two optimal sets that are not similar

The unit square and the rhombus made of two unit equilateral triangles sharing an edge both
determine exactly two distances, the minimum for four points of the plane
(`minimalDistinctDistances_four`). They are not similar: in the rhombus the point `(1, 0)` is at
distance `1` from each of the other three points, while every point of the unit square sees the two
squared distances `1` and `2`, and a dilation multiplies all distances by one ratio.

This is the case `n = 4` only, not the open problem (which asks for all large `n`).
-/

namespace ErdosSwarm.Erdos91

open _root_.Erdos91 EuclideanGeometry

/-- Two unit equilateral triangles sharing an edge: the rhombus with a `60°` angle. -/
noncomputable def rhombus : Finset ℝ² :=
  {!₂[0, 0], !₂[1, 0], !₂[1 / 2, Real.sqrt 3 / 2], !₂[3 / 2, Real.sqrt 3 / 2]}

/-- A point of `ℝ²` is determined by its first coordinate among points with distinct ones. -/
private lemma ne_of_apply_zero_ne {p q : ℝ²} (h : p 0 ≠ q 0) : p ≠ q := fun hpq => h (hpq ▸ rfl)

lemma rhombus_card : rhombus.card = 4 := by
  have h01 : (!₂[0, 0] : ℝ²) ≠ !₂[1, 0] := ne_of_apply_zero_ne (by norm_num)
  have h02 : (!₂[0, 0] : ℝ²) ≠ !₂[1 / 2, Real.sqrt 3 / 2] := ne_of_apply_zero_ne (by norm_num)
  have h03 : (!₂[0, 0] : ℝ²) ≠ !₂[3 / 2, Real.sqrt 3 / 2] := ne_of_apply_zero_ne (by norm_num)
  have h12 : (!₂[1, 0] : ℝ²) ≠ !₂[1 / 2, Real.sqrt 3 / 2] := ne_of_apply_zero_ne (by norm_num)
  have h13 : (!₂[1, 0] : ℝ²) ≠ !₂[3 / 2, Real.sqrt 3 / 2] := ne_of_apply_zero_ne (by norm_num)
  have h23 : (!₂[1 / 2, Real.sqrt 3 / 2] : ℝ²) ≠ !₂[3 / 2, Real.sqrt 3 / 2] :=
    ne_of_apply_zero_ne (by norm_num)
  rw [rhombus, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simpa only [Finset.mem_singleton] using h23
  · simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using ⟨h12, h13⟩
  · simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using ⟨h01, h02, h03⟩

/-- Two distinct points of the rhombus are at squared distance `1` or `3`. -/
lemma dist_sq_of_mem_rhombus {p q : ℝ²} (hp : p ∈ rhombus) (hq : q ∈ rhombus) (hne : p ≠ q) :
    dist p q ^ 2 = 1 ∨ dist p q ^ 2 = 3 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [rhombus, Finset.mem_insert, Finset.mem_singleton] at hp hq
  rw [dist_sq_eq]
  rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hne
    | (left; norm_num; done)
    | (right; norm_num; done)
    | (left; norm_num; nlinarith [h3])
    | (right; norm_num; nlinarith [h3])

/-- In the rhombus, the point `(1, 0)` is at distance `1` from each of the other three points. -/
lemma dist_sq_one_zero_of_mem_rhombus {q : ℝ²} (hq : q ∈ rhombus) (hne : q ≠ !₂[1, 0]) :
    dist (!₂[1, 0] : ℝ²) q ^ 2 = 1 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [rhombus, Finset.mem_insert, Finset.mem_singleton] at hq
  rw [dist_sq_eq]
  rcases hq with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hne
    | (norm_num; done)
    | (norm_num; nlinarith [h3])

lemma distanceSet_rhombus_subset : distanceSet rhombus ⊆ {1, Real.sqrt 3} := by
  intro d hd
  obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hpq
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases dist_sq_of_mem_rhombus hp hq hne with h | h
  · exact Or.inl ((sq_eq_sq₀ dist_nonneg zero_le_one).mp (by rw [h, one_pow]))
  · exact Or.inr (by rw [← h, Real.sqrt_sq dist_nonneg])

lemma distinctDistances_rhombus_le : distinctDistances rhombus ≤ 2 :=
  (Finset.card_le_card distanceSet_rhombus_subset).trans Finset.card_le_two

/-- The `60°` rhombus determines two distances, so it is optimal among 4-point sets. -/
theorem rhombus_optimal : IsOptimal rhombus 4 :=
  ⟨rhombus_card, by
    rw [minimalDistinctDistances_four]
    exact le_antisymm distinctDistances_rhombus_le (two_le_distinctDistances _ rhombus_card)⟩

/-- Every point of the unit square has another point of the square at squared distance `1` and
one at squared distance `2`. -/
lemma exists_dist_sq_of_mem_unitSquare {p : ℝ²} (hp : p ∈ unitSquare) :
    (∃ q ∈ unitSquare, dist p q ^ 2 = 1) ∧ ∃ q ∈ unitSquare, dist p q ^ 2 = 2 := by
  simp only [unitSquare, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨⟨!₂[0, 1], by simp [unitSquare], by rw [dist_sq_eq]; norm_num⟩,
      ⟨!₂[1, 1], by simp [unitSquare], by rw [dist_sq_eq]; norm_num⟩⟩
  · exact ⟨⟨!₂[0, 0], by simp [unitSquare], by rw [dist_sq_eq]; norm_num⟩,
      ⟨!₂[1, 0], by simp [unitSquare], by rw [dist_sq_eq]; norm_num⟩⟩
  · exact ⟨⟨!₂[0, 0], by simp [unitSquare], by rw [dist_sq_eq]; norm_num⟩,
      ⟨!₂[0, 1], by simp [unitSquare], by rw [dist_sq_eq]; norm_num⟩⟩
  · exact ⟨⟨!₂[0, 1], by simp [unitSquare], by rw [dist_sq_eq]; norm_num⟩,
      ⟨!₂[0, 0], by simp [unitSquare], by rw [dist_sq_eq]; norm_num⟩⟩

/-- The unit square is not similar to the `60°` rhombus. -/
theorem not_dilationEquivSimilar_unitSquare_rhombus :
    ¬ DilationEquivSimilar unitSquare rhombus := by
  rintro ⟨f, hf⟩
  -- the point of the square sent to `(1, 0)`
  have hmem : (!₂[1, 0] : ℝ²) ∈ (rhombus : Set ℝ²) := by simp [rhombus]
  rw [← hf] at hmem
  obtain ⟨p, hp, hfp⟩ := hmem
  -- every other point of the square is sent to a point at distance `1` from `(1, 0)`
  have key : ∀ q ∈ unitSquare, dist p q ^ 2 ≠ 0 →
      (Dilation.ratio f : ℝ) ^ 2 * dist p q ^ 2 = 1 := by
    intro q hq hne
    have hfq : f q ∈ rhombus := by
      have : f q ∈ (f '' (unitSquare : Set ℝ²)) := Set.mem_image_of_mem f hq
      rw [hf] at this
      exact this
    have hfne : f q ≠ !₂[1, 0] := by
      rw [← hfp]
      intro h
      rw [f.injective h, dist_self] at hne
      exact hne (by norm_num)
    have h1 := dist_sq_one_zero_of_mem_rhombus hfq hfne
    rw [← hfp, Dilation.dist_eq f p q, mul_pow] at h1
    exact_mod_cast h1
  obtain ⟨⟨q₁, hq₁, h₁⟩, ⟨q₂, hq₂, h₂⟩⟩ := exists_dist_sq_of_mem_unitSquare hp
  have e₁ := key q₁ hq₁ (by rw [h₁]; norm_num)
  have e₂ := key q₂ hq₂ (by rw [h₂]; norm_num)
  rw [h₁] at e₁
  rw [h₂] at e₂
  linarith

/-- For `n = 4` the optimal sets are not all similar: the unit square and the `60°` rhombus are
both optimal and are not related by a dilation equivalence. A solved small case of Erdős #91. -/
theorem not_uniqueMinimizer_four : ¬ UniqueMinimizer 4 := fun h =>
  not_dilationEquivSimilar_unitSquare_rhombus (h _ _ unitSquare_optimal rhombus_optimal)

end ErdosSwarm.Erdos91

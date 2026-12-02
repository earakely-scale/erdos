import ErdosSwarm.Erdos91

/-!
# Erdős #91 for three points

An optimal triple has the same number of distances as the unit equilateral triangle, hence
has a single positive side length. After scaling to unit side length, any bijection to the
reference triangle preserves distances. Successive reflections extend it to a plane isometry.
-/

namespace ErdosSwarm.Erdos91

open _root_.Erdos91 EuclideanGeometry

/-- Reflection in the perpendicular bisector takes `p` to `q` and fixes their equidistant points. -/
private lemma exists_bisector_reflection (p q : ℝ²) :
    ∃ f : ℝ² ≃ᵢ ℝ², f p = q ∧ ∀ x, dist x p = dist x q → f x = x := by
  let : Nonempty (AffineSubspace.perpBisector p q) :=
    ⟨⟨midpoint ℝ p q, AffineSubspace.midpoint_mem_perpBisector p q⟩⟩
  refine ⟨(reflection (AffineSubspace.perpBisector p q)).toIsometryEquiv, ?_, ?_⟩
  · change reflection _ p = q
    rw [reflection_apply_of_mem _ _ (AffineSubspace.midpoint_mem_perpBisector p q)]
    symm
    rw [eq_vadd_iff_vsub_eq, left_vsub_midpoint, right_vsub_midpoint,
      AffineSubspace.direction_perpBisector, map_smul, ← neg_vsub_eq_vsub_rev q p, map_neg,
      Submodule.reflection_orthogonalComplement_singleton_eq_neg, neg_neg]
  · intro x hx
    exact (reflection_eq_self_iff x).2 (AffineSubspace.mem_perpBisector_iff_dist_eq.2 hx)

/-- A distance-preserving correspondence between two finite labelled point configurations in the
plane extends to an isometry of the plane. -/
lemma exists_isometryEquiv_of_dist_eq_on_finset {ι : Type*} (s : Finset ι) (p q : ι → ℝ²)
    (h : ∀ i ∈ s, ∀ j ∈ s, dist (p i) (p j) = dist (q i) (q j)) :
    ∃ f : ℝ² ≃ᵢ ℝ², ∀ i ∈ s, f (p i) = q i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨IsometryEquiv.refl _, by simp⟩
  | insert i s hi ih =>
    obtain ⟨f, hf⟩ := ih fun j hj k hk =>
      h j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk)
    obtain ⟨g, hgi, hfix⟩ := exists_bisector_reflection (f (p i)) (q i)
    refine ⟨f.trans g, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hgi
    · change g (f (p j)) = q j
      rw [hf j hj]
      apply hfix
      calc
        dist (q j) (f (p i)) = dist (f (p j)) (f (p i)) := by rw [hf j hj]
        _ = dist (p j) (p i) := f.dist_eq _ _
        _ = dist (q j) (q i) := h j (Finset.mem_insert_of_mem hj) i (Finset.mem_insert_self ..)

/-- A bijection of finite planar sets which scales every distance by the same positive factor
is realized by a dilation equivalence of the plane. -/
lemma dilationEquivSimilar_of_dist_eq {A B : Finset ℝ²} (e : A ≃ B) {r : ℝ} (hr : 0 < r)
    (h : ∀ x y : A, dist (e x : ℝ²) (e y : ℝ²) = r * dist (x : ℝ²) (y : ℝ²)) :
    DilationEquivSimilar A B := by
  let s : ℝ² ≃ᵈ ℝ² := DilationEquiv.smulTorsor (0 : ℝ²) hr.ne'
  have hs (x y : ℝ²) : dist (s x) (s y) = r * dist x y := by
    simp [s, dist_eq_norm, ← smul_sub, norm_smul_of_nonneg hr.le]
  obtain ⟨f, hf⟩ := exists_isometryEquiv_of_dist_eq_on_finset Finset.univ
    (fun x : A => s x) (fun x => (e x : ℝ²)) (fun x _ y _ => (hs x y).trans (h x y).symm)
  refine ⟨s.trans f.toDilationEquiv, Set.ext fun y => ⟨?_, ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩
    change f (s x) ∈ B
    rw [show f (s x) = (e ⟨x, hx⟩ : ℝ²) from hf ⟨x, hx⟩ (Finset.mem_univ _)]
    exact (e ⟨x, hx⟩).property
  · intro hy
    obtain ⟨x, hx⟩ := e.surjective ⟨y, hy⟩
    exact ⟨x, x.property, (hf x (Finset.mem_univ _)).trans (congrArg Subtype.val hx)⟩

private lemma dist_eq_one_of_mem_equiTriangle {p q : ℝ²} (hp : p ∈ equiTriangle)
    (hq : q ∈ equiTriangle) (hpq : p ≠ q) : dist p q = 1 := by
  suffices h : dist p q ^ 2 = 1 by nlinarith [dist_nonneg (x := p) (y := q)]
  rw [dist_sq_eq]
  simp only [equiTriangle, Finset.mem_insert, Finset.mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
    first | exact (hpq rfl).elim | (norm_num <;> nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ))])

/-- The reference equilateral triangle determines exactly the distance one. -/
lemma distanceSet_equiTriangle : distanceSet equiTriangle = {1} := by
  apply Finset.eq_singleton_iff_unique_mem.mpr
  constructor
  · have hp : !₂[(0 : ℝ), 0] ∈ equiTriangle := by simp [equiTriangle]
    have hq : !₂[(1 : ℝ), 0] ∈ equiTriangle := by simp [equiTriangle]
    have hne : !₂[(0 : ℝ), 0] ≠ !₂[(1 : ℝ), 0] := by simp
    rw [← dist_eq_one_of_mem_equiTriangle hp hq hne]
    exact dist_mem_distanceSet hp hq hne
  · rintro d hd
    obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hpq
    exact dist_eq_one_of_mem_equiTriangle hp hq hne

/-- Every optimal three-point set is similar to the unit equilateral triangle. -/
theorem equiTriangle_unique_optimal (A : Finset ℝ²) (hA : IsOptimal A 3) :
    DilationEquivSimilar A equiTriangle := by
  have hT := _root_.Erdos91.erdos_91.test.equiTriangle_optimal
  have hcard : (distanceSet A).card = 1 := by
    change distinctDistances A = 1
    rw [hA.2, ← hT.2, distinctDistances, distanceSet_equiTriangle, Finset.card_singleton]
  obtain ⟨r, hset⟩ := Finset.card_eq_one.mp hcard
  have hr : 0 < r := by
    have hmem : r ∈ distanceSet A := hset.symm ▸ Finset.mem_singleton_self r
    obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.mp hmem
    exact dist_pos.mpr (Finset.mem_offDiag.mp hpq).2.2
  let e := Finset.equivOfCardEq (hA.1.trans hT.1.symm)
  apply dilationEquivSimilar_of_dist_eq e (inv_pos.mpr hr)
  intro x y
  by_cases hxy : x = y
  · simp [hxy]
  · have hd := dist_mem_distanceSet x.property y.property (Subtype.coe_injective.ne hxy)
    rw [hset, Finset.mem_singleton] at hd
    rw [dist_eq_one_of_mem_equiTriangle (e x).property (e y).property
      (Subtype.coe_injective.ne (e.injective.ne hxy)), hd, inv_mul_cancel₀ hr.ne']

/-- Any two optimal three-point sets are similar. -/
theorem uniqueMinimizer_three : UniqueMinimizer 3 := by
  intro A B hA hB
  obtain ⟨f, hf⟩ := equiTriangle_unique_optimal A hA
  obtain ⟨g, hg⟩ := equiTriangle_unique_optimal B hB
  refine ⟨f.trans g.symm, ?_⟩
  calc
    _ = g.symm '' (f '' (A : Set ℝ²)) := (Set.image_image g.symm f _).symm
    _ = (B : Set ℝ²) := by rw [hf, ← hg]; exact g.toEquiv.symm_image_image _

end ErdosSwarm.Erdos91

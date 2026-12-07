import ErdosSwarm.Erdos91Similarity
import ErdosSwarm.Erdos91TwoDistances
import ErdosSwarm.Erdos91ProfileEquations

/-!
# Five distance profiles from eight planar points

The geometric reduction in `experiments/erdos91/eight-three-distances/NOTES.md`
uses an isosceles triangle with unit legs and squared base length strictly between
zero and four. The Gram determinant of the two legs and the vector between two
further points gives their pair equation. It also proves that their profiles
determine the points uniquely. Taking one point at the apex gives the vertex equation.
-/

namespace ErdosSwarm.Erdos91

open _root_.Erdos91 EuclideanGeometry ThreeDistance

private lemma distanceSet_pos {A : Finset ℝ²} {d : ℝ} (hd : d ∈ distanceSet A) : 0 < d := by
  obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.mp hd
  exact dist_pos.mpr (Finset.mem_offDiag.mp hpq).2.2

/-- A chord of squared length at least four on a unit circle has midpoint at the center. -/
private lemma midpoint_of_long_chord {o u v : ℝ²} (hu : dist o u = 1) (hv : dist o v = 1)
    (h : 4 ≤ dist u v ^ 2) : midpoint ℝ u v = o := by
  have hm := dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq o u v
  rw [hu, hv] at hm
  apply Eq.symm
  apply dist_eq_zero.mp
  nlinarith [sq_nonneg (dist o (midpoint ℝ u v))]

/-- After a dilation, two of three neighbors at a common radius give the unit legs
of a triangle with a positive squared base strictly below four. -/
private lemma exists_unit_anchors {A : Finset ℝ²} (hA : 8 ≤ A.card)
    (hD : distinctDistances A ≤ 3) :
    ∃ (B : Finset ℝ²) (o u v : ℝ²), 8 ≤ B.card ∧ distinctDistances B = 3 ∧
      o ∈ B ∧ u ∈ B ∧ v ∈ B ∧ dist o u = 1 ∧ dist o v = 1 ∧
      0 < dist u v ^ 2 ∧ dist u v ^ 2 < 4 := by
  classical
  have hthree : distinctDistances A = 3 :=
    le_antisymm hD (three_le_distinctDistances (by omega))
  obtain ⟨o, ho⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  have maps (p : ℝ²) (hp : p ∈ A.erase o) : dist o p ∈ distanceSet A :=
    dist_mem_distanceSet ho (Finset.mem_erase.mp hp).2 (Finset.mem_erase.mp hp).1.symm
  obtain ⟨d, hd, hfiber⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to maps
    (show (distanceSet A).card * 2 < (A.erase o).card by
      change (distanceSet A).card = 3 at hthree
      rw [hthree, Finset.card_erase_of_mem ho]
      omega)
  obtain ⟨u, v, w, hu, hv, hw, huv, huw, hvw⟩ := Finset.two_lt_card_iff.mp hfiber
  simp only [Finset.mem_filter, Finset.mem_erase] at hu hv hw
  have hdpos := distanceSet_pos hd
  let f : ℝ² ≃ᵈ ℝ² := DilationEquiv.smulTorsor (0 : ℝ²) (inv_ne_zero hdpos.ne')
  let B := A.map f.toEquiv.toEmbedding
  have mem {p : ℝ²} (hp : p ∈ A) : f p ∈ B := Finset.mem_map.mpr ⟨p, hp, rfl⟩
  have unit {p : ℝ²} (hp : dist o p = d) : dist (f o) (f p) = 1 := by
    simp [f, DilationEquiv.smulTorsor_apply, vadd_eq_add, dist_smul₀, hp,
      Real.norm_eq_abs, abs_of_pos hdpos, hdpos.ne']
  have pair : ∃ q ∈ B, dist (f o) q = 1 ∧ f u ≠ q ∧ dist (f u) q ^ 2 < 4 := by
    by_cases h : dist (f u) (f v) ^ 2 < 4
    · exact ⟨f v, mem hv.1.2, unit hv.2, f.injective.ne huv, h⟩
    refine ⟨f w, mem hw.1.2, unit hw.2, f.injective.ne huw, ?_⟩
    by_contra! h'
    have hm := midpoint_of_long_chord (unit hu.2) (unit hv.2) (le_of_not_gt h)
    have hm' := midpoint_of_long_chord (unit hu.2) (unit hw.2) h'
    exact (f.injective.ne hvw) (((midpoint_eq_iff' ℝ).mp hm).symm.trans
      ((midpoint_eq_iff' ℝ).mp hm'))
  obtain ⟨q, hq, hoq, huq, hshort⟩ := pair
  exact ⟨B, f o, f u, q, by simpa [B] using hA,
    (distinctDistances_map_dilationEquiv f A).trans hthree, mem ho, mem hu.1.2, hq,
    unit hu.2, hoq, sq_pos_of_pos (dist_pos.mpr huq), hshort⟩

private noncomputable def readings (o u v p : ℝ²) : ℝ × ℝ × ℝ :=
  (dist o p ^ 2, dist u p ^ 2, dist v p ^ 2)

/-- Twice the dot products with the two unit legs can be read from the distance
profiles. The zero Gram determinant then recovers the squared distance of a pair. -/
private lemma pair_identity {o u v : ℝ²} {s : ℝ} (hu : dist o u = 1) (hv : dist o v = 1)
    (hs : dist u v ^ 2 = s) (p q : ℝ²) :
    pair s (dist p q ^ 2) (readings o u v p) (readings o u v q) = 0 := by
  let dot2 (a : ℝ²) := (dist o p ^ 2 - dist a p ^ 2) - (dist o q ^ 2 - dist a q ^ 2)
  have hdot (a : ℝ²) : dot2 a / 2 =
      (a 0 - o 0) * (p 0 - q 0) + (a 1 - o 1) * (p 1 - q 1) := by
    simp only [dot2, dist_sq_eq]
    ring
  have leg {a : ℝ²} (ha : dist o a = 1) :
      1 = (a 0 - o 0) * (a 0 - o 0) + (a 1 - o 1) * (a 1 - o 1) := by
    have h : dist o a ^ 2 = 1 := by rw [ha, one_pow]
    rw [dist_sq_eq] at h
    linear_combination -h
  have base : 1 - s / 2 = (u 0 - o 0) * (v 0 - o 0) + (u 1 - o 1) * (v 1 - o 1) := by
    rw [dist_sq_eq] at hs
    linear_combination (leg hu + leg hv + hs) / 2
  have G := gram_eq_zero (u 0 - o 0) (u 1 - o 1) (v 0 - o 0) (v 1 - o 1)
    (p 0 - q 0) (p 1 - q 1) 1 1 (dist p q ^ 2) (1 - s / 2) (dot2 v / 2) (dot2 u / 2)
    (leg hu) (leg hv) (by rw [dist_sq_eq]; ring) base (hdot v) (hdot u)
  have hsum : axisSum (readings o u v p) - axisSum (readings o u v q) = dot2 u + dot2 v := by
    simp only [axisSum, readings, dot2]
    ring
  have hdiff : axisDiff (readings o u v p) - axisDiff (readings o u v q) = dot2 u - dot2 v := by
    simp only [axisDiff, readings, dot2]
    ring
  rw [pair, phi, hsum, hdiff]
  linear_combination -16 * G

/-- Label the other two elements of a three-element set so that the base is either
the distinguished element `1` or the first new label. -/
private lemma order_labels {D : Finset ℝ} {s : ℝ} (hcard : D.card = 3)
    (hone : 1 ∈ D) (hs : s ∈ D) :
    ∃ x ∈ D, ∃ y ∈ D, x ≠ 1 ∧ y ≠ 1 ∧ x ≠ y ∧ (s = 1 ∨ s = x) ∧
      ∀ d ∈ D, d = 1 ∨ d = x ∨ d = y := by
  classical
  have htwo : (D.erase 1).card = 2 := by rw [Finset.card_erase_of_mem hone, hcard]
  obtain ⟨x, y, hxy, he⟩ := Finset.card_eq_two.mp htwo
  have hx : x ∈ D.erase 1 := by simp [he]
  have hy : y ∈ D.erase 1 := by simp [he]
  have all (d : ℝ) (hd : d ∈ D) : d = 1 ∨ d = x ∨ d = y := by
    by_cases h : d = 1
    · exact Or.inl h
    · have := Finset.mem_erase.mpr ⟨h, hd⟩
      exact Or.inr (by simpa [he] using this)
  obtain ⟨hx1, hxD⟩ := Finset.mem_erase.mp hx
  obtain ⟨hy1, hyD⟩ := Finset.mem_erase.mp hy
  by_cases hsy : s = y
  · exact ⟨y, hyD, x, hxD, hy1, hx1, hxy.symm, Or.inr hsy,
      fun d hd => (all d hd).imp_right Or.symm⟩
  · exact ⟨x, hxD, y, hyD, hx1, hy1, hxy,
      (all s hs).imp_right (fun h => h.resolve_right hsy), all⟩

private lemma squared_labels {B : Finset ℝ²} (hD : distinctDistances B = 3)
    {o u v : ℝ²} (ho : o ∈ B) (hu : u ∈ B) (hv : v ∈ B)
    (hou : dist o u = 1) (hs : 0 < dist u v ^ 2) :
    ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ x ≠ 1 ∧ y ≠ 1 ∧ x ≠ y ∧
      (dist u v ^ 2 = 1 ∨ dist u v ^ 2 = x) ∧
      ∀ p ∈ B, ∀ q ∈ B, p ≠ q → dist p q ^ 2 = 1 ∨ dist p q ^ 2 = x ∨ dist p q ^ 2 = y := by
  classical
  let D := (distanceSet B).image (fun d => d ^ 2)
  have card : D.card = 3 := (Finset.card_image_of_injOn
    (fun _ ha _ hb => (sq_eq_sq₀ (distanceSet_pos ha).le (distanceSet_pos hb).le).mp)).trans hD
  have pos {a : ℝ} (ha : a ∈ D) : 0 < a := by
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ha
    exact sq_pos_of_pos (distanceSet_pos hd)
  have mem {p q : ℝ²} (hp : p ∈ B) (hq : q ∈ B) (hpq : p ≠ q) : dist p q ^ 2 ∈ D :=
    Finset.mem_image_of_mem _ (dist_mem_distanceSet hp hq hpq)
  have hou' : o ≠ u := by rintro rfl; simp at hou
  have huv : u ≠ v := by rintro rfl; simp at hs
  have hone : 1 ∈ D := by simpa [hou] using mem ho hu hou'
  obtain ⟨x, hx, y, hy, hx1, hy1, hxy, hbase, all⟩ := order_labels card hone (mem hu hv huv)
  exact ⟨x, y, pos hx, pos hy, hx1, hy1, hxy, hbase,
    fun _ hp _ hq hpq => all _ (mem hp hq hpq)⟩

/-- Pack the three label indices as the digits of a base-three number. -/
private lemma exists_decode {x y r h j : ℝ} (hr : r = 1 ∨ r = x ∨ r = y)
    (hh : h = 1 ∨ h = x ∨ h = y) (hj : j = 1 ∨ j = x ∨ j = y) :
    ∃ i : Fin 27, decode x y i = (r, h, j) := by
  have digit {d : ℝ} (hd : d = 1 ∨ d = x ∨ d = y) : ∃ k : Fin 3, label x y k = d := by
    rcases hd with hd | hd | hd
    · exact ⟨0, hd.symm⟩
    · exact ⟨1, hd.symm⟩
    · exact ⟨2, hd.symm⟩
  obtain ⟨a, rfl⟩ := digit hr
  obtain ⟨b, rfl⟩ := digit hh
  obtain ⟨c, rfl⟩ := digit hj
  refine ⟨⟨9 * a.val + 3 * b.val + c.val, by omega⟩, ?_⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl

private lemma five_profiles_of_anchors {B : Finset ℝ²} (hB : 8 ≤ B.card) {o u v : ℝ²}
    (ho : o ∈ B) (hu : u ∈ B) (hv : v ∈ B) (hou : dist o u = 1) (hov : dist o v = 1)
    {x y s : ℝ} (hs : dist u v ^ 2 = s) (hs0 : 0 < s) (hs4 : s < 4)
    (labels : ∀ p ∈ B, ∀ q ∈ B, p ≠ q →
      dist p q ^ 2 = 1 ∨ dist p q ^ 2 = x ∨ dist p q ^ 2 = y) :
    ∃ S : Finset (Fin 27), S.card = 5 ∧ Equations x y s S := by
  classical
  let triangle : Finset ℝ² := {o, u, v}
  have hsize : 5 ≤ (B \ triangle).card := by
    have := Finset.card_le_card_sdiff_add_card (s := B) (t := triangle)
    have : triangle.card ≤ 3 := Finset.card_le_three
    omega
  obtain ⟨T, hT, hcard⟩ := Finset.exists_subset_card_eq hsize
  have mem (p : T) : (p : ℝ²) ∈ B := (Finset.mem_sdiff.mp (hT p.property)).1
  have profile (p : T) : ∃ i : Fin 27, decode x y i = readings o u v p := by
    have hn : (p : ℝ²) ≠ o ∧ (p : ℝ²) ≠ u ∧ (p : ℝ²) ≠ v := by
      simpa [triangle] using (Finset.mem_sdiff.mp (hT p.property)).2
    exact exists_decode (labels o ho p (mem p) hn.1.symm) (labels u hu p (mem p) hn.2.1.symm)
      (labels v hv p (mem p) hn.2.2.symm)
  choose idx hidx using profile
  have metric (p q : T) :
      pair s (dist (p : ℝ²) q ^ 2) (decode x y (idx p)) (decode x y (idx q)) = 0 := by
    rw [hidx, hidx]
    exact pair_identity hou hov hs p q
  have inj : Function.Injective idx := by
    intro p q heq
    by_contra hpq
    have hd : dist (p : ℝ²) q ≠ 0 := (dist_pos.mpr (Subtype.coe_injective.ne hpq)).ne'
    simpa [heq, pair, phi, hs0.ne', (sub_pos.mpr hs4).ne', hd] using metric p q
  refine ⟨Finset.univ.image idx, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_coe, hcard]
  · intro i hi
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hi
    have hsum : axisSum (readings o u v o) = 0 := by
      norm_num [axisSum, readings, dist_comm u o, dist_comm v o, hou, hov]
    have hdiff : axisDiff (readings o u v o) = 0 := by
      simp [axisDiff, readings, dist_comm u o, dist_comm v o, hou, hov]
    have hr : (readings o u v p).1 = dist o (p : ℝ²) ^ 2 := rfl
    simpa only [vertex, hidx p, hr, pair, hsum, hdiff, sub_zero,
      dist_comm (p : ℝ²) o] using pair_identity hou hov hs p o
  · intro i hi j hj hij
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hj
    have hpq : (p : ℝ²) ≠ q := fun h => hij (congrArg idx (Subtype.ext h))
    have h := metric p q
    rcases labels p (mem p) q (mem q) hpq with he | he | he <;>
      rw [he] at h <;> simp [edge, h]

/-- A planar set of at least eight points determining at most three distances gives
five distinct profiles satisfying all vertex and pair equations for a nondegenerate
isosceles triangle with unit legs. -/
theorem exists_five_profiles_of_distinctDistances_le_three {A : Finset ℝ²} (hA : 8 ≤ A.card)
    (hD : distinctDistances A ≤ 3) :
    ∃ x y s : ℝ, 0 < x ∧ 0 < y ∧ x ≠ 1 ∧ y ≠ 1 ∧ x ≠ y ∧ (s = 1 ∨ s = x) ∧
      0 < s ∧ s < 4 ∧ ∃ S : Finset (Fin 27), S.card = 5 ∧ ThreeDistance.Equations x y s S := by
  obtain ⟨B, o, u, v, hB, hthree, ho, hu, hv, hou, hov, hs0, hs4⟩ :=
    exists_unit_anchors hA hD
  obtain ⟨x, y, hx, hy, hx1, hy1, hxy, hbase, labels⟩ :=
    squared_labels hthree ho hu hv hou hs0
  exact ⟨x, y, dist u v ^ 2, hx, hy, hx1, hy1, hxy, hbase, hs0, hs4,
    five_profiles_of_anchors hB ho hu hv hou hov rfl hs0 hs4 labels⟩

end ErdosSwarm.Erdos91

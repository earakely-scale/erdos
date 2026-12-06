import Mathlib.NumberTheory.Real.GoldenRatio
import ErdosSwarm.Erdos91TwoDistances
import ErdosSwarm.Erdos91Three

/-!
# Erdős #91 for five points: the regular pentagon is the unique optimal set

Five planar points determine at least two distances, and the regular pentagon determines
exactly two, so an optimal five-point set is a two-distance set. In such a set each point
sees each distance exactly twice (`card_neighbors_eq_two_of_five`), so the pairs at the
smaller distance `r` form a 2-regular graph on five vertices without triangles
(`card_le_four_of_equilateral`), i.e. a 5-cycle `a₀a₁a₂a₃a₄`, and every other pair is at the
larger distance `t`. The Gram identity for `a₀, a₁, a₂, a₃` gives
`(t² + r²)(t⁴ - 3t²r² + r⁴) = 0`, hence `t = φ r` with `φ` the golden ratio. So every optimal
set is labelled like a regular pentagon, and any two such labellings differ by a similarity.

Status: a Lean-checked solved variant of Erdős #91 (`Erdos91.erdos_91.variants.five`); a
published proof is due to Kovács [Ko24c] (arXiv:2412.05190). The asymptotic problem stays open.
-/

namespace ErdosSwarm.Erdos91

open _root_.Erdos91 EuclideanGeometry Real

/-- Distances in a regular pentagon with unit side, by cyclic separation of the vertices. -/
noncomputable def pentDist : Fin 5 → ℝ := ![0, 1, goldenRatio, goldenRatio, 1]

/-- `v` lists the vertices of a regular pentagon with side `s` in cyclic order. -/
def IsPentagon (v : Fin 5 → ℝ²) (s : ℝ) : Prop :=
  ∀ i j : Fin 5, dist (v i) (v j) = s * pentDist (j - i)

lemma pentDist_pos {k : Fin 5} (hk : k ≠ 0) : 0 < pentDist k := by
  fin_cases k
  · exact absurd rfl hk
  all_goals simp only [pentDist]
  all_goals first | exact goldenRatio_pos | norm_num

lemma pentDist_cases (k : Fin 5) : pentDist k = 0 ∨ pentDist k = 1 ∨ pentDist k = goldenRatio := by
  fin_cases k <;> simp [pentDist]

/-- The ten side and diagonal lengths determine a pentagon labelling. -/
lemma isPentagon_of_cycle {v : Fin 5 → ℝ²} {s : ℝ}
    (h01 : dist (v 0) (v 1) = s) (h12 : dist (v 1) (v 2) = s) (h23 : dist (v 2) (v 3) = s)
    (h34 : dist (v 3) (v 4) = s) (h40 : dist (v 4) (v 0) = s)
    (h02 : dist (v 0) (v 2) = s * goldenRatio) (h03 : dist (v 0) (v 3) = s * goldenRatio)
    (h13 : dist (v 1) (v 3) = s * goldenRatio) (h14 : dist (v 1) (v 4) = s * goldenRatio)
    (h24 : dist (v 2) (v 4) = s * goldenRatio) : IsPentagon v s := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [pentDist, h01, h12, h23, h34, h40, h02, h03, h13, h14, h24, dist_comm (v 1) (v 0),
      dist_comm (v 2) (v 1), dist_comm (v 3) (v 2), dist_comm (v 4) (v 3),
      dist_comm (v 0) (v 4), dist_comm (v 2) (v 0), dist_comm (v 3) (v 0),
      dist_comm (v 3) (v 1), dist_comm (v 4) (v 1), dist_comm (v 4) (v 2)]

lemma IsPentagon.injective {v : Fin 5 → ℝ²} {s : ℝ} (h : IsPentagon v s) (hs : 0 < s) :
    Function.Injective v := by
  intro i j hij
  by_contra hne
  have hd := h i j
  rw [hij, dist_self] at hd
  have := mul_pos hs (pentDist_pos (sub_ne_zero.mpr (Ne.symm hne)))
  linarith

lemma IsPentagon.card_image {v : Fin 5 → ℝ²} {s : ℝ} (h : IsPentagon v s) (hs : 0 < s) :
    (Finset.univ.image v).card = 5 := by
  rw [Finset.card_image_of_injective _ (h.injective hs)]
  rfl

lemma IsPentagon.distanceSet_subset {v : Fin 5 → ℝ²} {s : ℝ} (h : IsPentagon v s) :
    distanceSet (Finset.univ.image v) ⊆ {s, s * goldenRatio} := by
  intro d hd
  obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hpq
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hq
  change dist (v i) (v j) ∈ ({s, s * goldenRatio} : Finset ℝ)
  rw [h i j]
  rcases pentDist_cases (j - i) with h0 | h1 | hφ
  · exfalso
    apply hne
    rw [← dist_eq_zero, h i j, h0, mul_zero]
  · simp [h1]
  · simp [hφ]

lemma IsPentagon.distinctDistances_le {v : Fin 5 → ℝ²} {s : ℝ} (h : IsPentagon v s) :
    distinctDistances (Finset.univ.image v) ≤ 2 :=
  (Finset.card_le_card h.distanceSet_subset).trans Finset.card_le_two

/- A regular pentagon with side `2`. -/

/-- Height of the two upper side vertices of the reference pentagon. -/
noncomputable def pentH : ℝ := Real.sqrt (goldenRatio + 2)

lemma pentH_sq : pentH ^ 2 = goldenRatio + 2 :=
  Real.sq_sqrt (by linarith [goldenRatio_pos])

/-- The vertices `(-1,0)`, `(1,0)`, `(φ,h)`, `(0,φh)`, `(-φ,h)` with `h = √(φ+2)`. -/
noncomputable def pentagonVertex : Fin 5 → ℝ² :=
  ![!₂[-1, 0], !₂[1, 0], !₂[goldenRatio, pentH], !₂[0, goldenRatio * pentH],
    !₂[-goldenRatio, pentH]]

private lemma dist_eq_of_sq {p q : ℝ²} {c : ℝ} (hc : 0 ≤ c) (h : dist p q ^ 2 = c ^ 2) :
    dist p q = c :=
  (sq_eq_sq₀ dist_nonneg hc).mp h

lemma isPentagon_pentagonVertex : IsPentagon pentagonVertex 2 := by
  have hf := goldenRatio_sq
  have hh := pentH_sq
  have hφ : (0 : ℝ) ≤ 2 * goldenRatio := by linarith [goldenRatio_pos]
  have e0 : pentagonVertex 0 = !₂[-1, 0] := rfl
  have e1 : pentagonVertex 1 = !₂[1, 0] := rfl
  have e2 : pentagonVertex 2 = !₂[goldenRatio, pentH] := rfl
  have e3 : pentagonVertex 3 = !₂[0, goldenRatio * pentH] := rfl
  have e4 : pentagonVertex 4 = !₂[-goldenRatio, pentH] := rfl
  apply isPentagon_of_cycle <;> apply dist_eq_of_sq (by first | exact hφ | norm_num) <;>
    simp only [dist_sq_eq, e0, e1, e2, e3, e4, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    first
    | linear_combination (0 : ℝ) * hh
    | linear_combination hh - 3 * hf
    | linear_combination goldenRatio ^ 2 * hh + (goldenRatio - 1) * hf
    | linear_combination hh + hf
    | linear_combination (goldenRatio - 1) ^ 2 * hh + (goldenRatio + 2) * hf

lemma pentagon_card : (Finset.univ.image pentagonVertex).card = 5 :=
  isPentagon_pentagonVertex.card_image two_pos

/- Five points determine at least two distances. -/

lemma two_le_distinctDistances_of_five {A : Finset ℝ²} (hA : A.card = 5) :
    2 ≤ distinctDistances A := by
  classical
  by_contra! hlt
  obtain ⟨a, ha⟩ : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨b, hb, hba⟩ := Finset.exists_mem_ne (by omega : 1 < A.card) a
  obtain ⟨c, hc, hcab⟩ : ∃ c ∈ A, c ∉ ({a, b} : Finset ℝ²) :=
    Finset.exists_mem_notMem_of_card_lt_card
      (by have := Finset.card_le_two (a := a) (b := b); omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcab
  have hle : (distanceSet A).card ≤ 1 := by unfold distinctDistances at hlt; omega
  have hall := Finset.card_le_one.mp hle
  have hab := dist_mem_distanceSet ha hb hba.symm
  have := card_le_four_of_equilateral (by omega) ha hb hc hba.symm
    (hall _ (dist_mem_distanceSet ha hc (Ne.symm hcab.1)) _ hab)
    (hall _ (dist_mem_distanceSet hb hc (Ne.symm hcab.2)) _ hab)
  omega

lemma minimalDistinctDistances_five : minimalDistinctDistances ℝ² 5 = 2 := by
  unfold minimalDistinctDistances
  apply le_antisymm
  · exact Nat.sInf_le ⟨_, pentagon_card, le_antisymm isPentagon_pentagonVertex.distinctDistances_le
      (two_le_distinctDistances_of_five pentagon_card)⟩
  · refine le_csInf ⟨_, _, pentagon_card, rfl⟩ ?_
    rintro m ⟨A, hA, rfl⟩
    exact two_le_distinctDistances_of_five hA

/-- The reference pentagon has five points and exactly two distances, `2` and `2φ`. -/
theorem pentagon_witness : (Finset.univ.image pentagonVertex).card = 5 ∧
    distinctDistances (Finset.univ.image pentagonVertex) = 2 :=
  ⟨pentagon_card, le_antisymm isPentagon_pentagonVertex.distinctDistances_le
    (two_le_distinctDistances_of_five pentagon_card)⟩

/-- The reference pentagon is optimal for five points. -/
theorem pentagon_optimal : IsOptimal (Finset.univ.image pentagonVertex) 5 :=
  ⟨pentagon_card, by
    rw [minimalDistinctDistances_five]
    exact le_antisymm isPentagon_pentagonVertex.distinctDistances_le
      (two_le_distinctDistances_of_five pentagon_card)⟩

/- Every planar two-distance five-point set is a regular pentagon. -/

private lemma eq_or_eq_of_card_le_two {α : Type*} [DecidableEq α] {s : Finset α}
    (hs : s.card ≤ 2) {x y z : α} (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) (hz : z ∈ s) :
    z = x ∨ z = y := by
  by_contra h
  push Not at h
  have : 2 < s.card := Finset.two_lt_card_iff.mpr ⟨x, y, z, hx, hy, hz, hxy, h.1.symm, h.2.symm⟩
  omega

private lemma exists_ne_of_card_two {α : Type*} [DecidableEq α] {s : Finset α} (hs : s.card = 2)
    (x : α) : ∃ y ∈ s, y ≠ x := by
  obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hs
  by_cases h : p = x
  · exact ⟨q, by simp, fun h' => hpq (h.trans h'.symm)⟩
  · exact ⟨p, by simp, h⟩

/-- The Gram identity for an isosceles trapezoid with three sides of squared length `S` and
the fourth side and both diagonals of squared length `X`. -/
private lemma trapezoid_relation (x0 y0 x1 y1 x2 y2 x3 y3 S X : ℝ)
    (h01 : (x0 - x1) ^ 2 + (y0 - y1) ^ 2 = S) (h12 : (x1 - x2) ^ 2 + (y1 - y2) ^ 2 = S)
    (h23 : (x2 - x3) ^ 2 + (y2 - y3) ^ 2 = S) (h02 : (x0 - x2) ^ 2 + (y0 - y2) ^ 2 = X)
    (h13 : (x1 - x3) ^ 2 + (y1 - y3) ^ 2 = X) (h03 : (x0 - x3) ^ 2 + (y0 - y3) ^ 2 = X) :
    (X + S) * (X ^ 2 - 3 * X * S + S ^ 2) = 0 := by
  have G := gram_eq_zero (x1 - x0) (y1 - y0) (x2 - x0) (y2 - y0) (x3 - x0) (y3 - y0)
    S X X (X / 2) ((2 * X - S) / 2) (S / 2)
    (by linear_combination -h01) (by linear_combination -h02) (by linear_combination -h03)
    (by linear_combination (-h01 - h02 + h12) / 2)
    (by linear_combination (-h02 - h03 + h23) / 2)
    (by linear_combination (-h01 - h03 + h13) / 2)
  linear_combination (-4) * G

/-- In the trapezoid above with `0 < r < t`, the ratio `t / r` is the golden ratio. -/
private lemma eq_goldenRatio_mul {r t : ℝ} (hr : 0 < r) (hrt : r < t)
    (h : (t ^ 2 + r ^ 2) * ((t ^ 2) ^ 2 - 3 * t ^ 2 * r ^ 2 + (r ^ 2) ^ 2) = 0) :
    t = r * goldenRatio := by
  have hpos : 0 < t ^ 2 + r ^ 2 := by positivity
  have h1 : (t ^ 2 - t * r - r ^ 2) * (t ^ 2 + t * r - r ^ 2) = 0 := by
    have := (mul_eq_zero.mp h).resolve_left hpos.ne'
    linear_combination this
  have h2 : 0 < t ^ 2 + t * r - r ^ 2 := by nlinarith
  have h3 : t ^ 2 - t * r - r ^ 2 = 0 := (mul_eq_zero.mp h1).resolve_right h2.ne'
  have h4 : (t - goldenRatio * r) * (t - goldenConj * r) = 0 := by
    linear_combination h3 - t * r * goldenRatio_add_goldenConj +
      r ^ 2 * goldenRatio_mul_goldenConj
  have h5 : 0 < t - goldenConj * r := by nlinarith [goldenConj_neg]
  have h6 := (mul_eq_zero.mp h4).resolve_right h5.ne'
  linarith

/-- Every planar five-point set with at most two distances is a regular pentagon. -/
theorem exists_isPentagon {A : Finset ℝ²} (hA : A.card = 5) (hD : distinctDistances A ≤ 2) :
    ∃ v : Fin 5 → ℝ², ∃ s : ℝ, 0 < s ∧ Finset.univ.image v = A ∧ IsPentagon v s := by
  classical
  have hD' : (distanceSet A).card ≤ 2 := hD
  obtain ⟨a0, ha0⟩ : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨b, hb, hba⟩ := Finset.exists_mem_ne (by omega : 1 < A.card) a0
  have hne : (distanceSet A).Nonempty := ⟨_, dist_mem_distanceSet hb ha0 hba⟩
  set r := (distanceSet A).min' hne with hr_def
  have hr : r ∈ distanceSet A := Finset.min'_mem _ _
  have hpos : ∀ d ∈ distanceSet A, 0 < d := by
    intro d hd
    obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.mp hd
    exact dist_pos.mpr (Finset.mem_offDiag.mp hpq).2.2
  have hrpos := hpos r hr
  -- neighbours at the smaller distance
  let N : ℝ² → Finset ℝ² := fun a => (A.erase a).filter fun x => dist a x = r
  have hN {a x : ℝ²} : x ∈ N a ↔ x ∈ A ∧ x ≠ a ∧ dist a x = r := by
    simp only [N, Finset.mem_filter, Finset.mem_erase]
    tauto
  have hN2 {a : ℝ²} (ha : a ∈ A) : (N a).card = 2 :=
    card_neighbors_eq_two_of_five hA hD ha hr
  have adj {a x : ℝ²} (ha : a ∈ A) (hx : x ∈ A) (hxa : x ≠ a) (hd : dist x a = r) :
      x ∈ N a := hN.mpr ⟨hx, hxa, by rw [dist_comm]; exact hd⟩
  have noTri {a b c : ℝ²} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hab : a ≠ b)
      (h1 : dist a b = r) (h2 : dist a c = r) (h3 : dist b c = r) : False := by
    have := card_le_four_of_equilateral hD ha hb hc hab (h2.trans h1.symm) (h3.trans h1.symm)
    omega
  -- the cycle a0 a1 a2 a3 a4
  obtain ⟨a1, a4, n14, hN0⟩ := Finset.card_eq_two.mp (hN2 ha0)
  have m1 : a1 ∈ N a0 := by rw [hN0]; simp
  have m4 : a4 ∈ N a0 := by rw [hN0]; simp
  obtain ⟨ha1, n10, d01⟩ := hN.mp m1
  obtain ⟨ha4, n40, d04⟩ := hN.mp m4
  have u0 {x : ℝ²} (hx : x ∈ N a0) : x = a1 ∨ x = a4 := by
    rw [hN0] at hx; simpa using hx
  have m10 : a0 ∈ N a1 := adj ha1 ha0 n10.symm d01
  obtain ⟨a2, m2, n20⟩ := exists_ne_of_card_two (hN2 ha1) a0
  obtain ⟨ha2, n21, d12⟩ := hN.mp m2
  have u1 {x : ℝ²} (hx : x ∈ N a1) : x = a0 ∨ x = a2 :=
    eq_or_eq_of_card_le_two (hN2 ha1).le m10 m2 n20.symm hx
  have n24 : a2 ≠ a4 := by
    intro h
    rw [h] at d12
    exact noTri ha0 ha1 ha4 n10.symm d01 d04 d12
  obtain ⟨a3, ha3, h3⟩ : ∃ a3 ∈ A, a3 ∉ ({a0, a1, a2, a4} : Finset ℝ²) :=
    Finset.exists_mem_notMem_of_card_lt_card (by
      have := Finset.card_le_three (a := a1) (b := a2) (c := a4)
      have := Finset.card_insert_le a0 ({a1, a2, a4} : Finset ℝ²)
      omega)
  obtain ⟨n30, n31, n32, n34⟩ : a3 ≠ a0 ∧ a3 ≠ a1 ∧ a3 ≠ a2 ∧ a3 ≠ a4 := by simpa using h3
  have hcover : ∀ x ∈ A, x = a0 ∨ x = a1 ∨ x = a2 ∨ x = a3 ∨ x = a4 := by
    have hsub : ({a0, a1, a2, a3, a4} : Finset ℝ²) ⊆ A := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
    have hS : ({a0, a1, a2, a3, a4} : Finset ℝ²).card = 5 := by
      rw [Finset.card_insert_of_notMem (by simp [n10.symm, n20.symm, n30.symm, n40.symm]),
        Finset.card_insert_of_notMem (by simp [n21.symm, n31.symm, n14]),
        Finset.card_insert_of_notMem (by simp [n32.symm, n24]), Finset.card_pair n34]
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hA, hS])
    intro x hx
    rw [← heq] at hx
    simpa using hx
  -- the second neighbour of a2 is a3
  have m21 : a1 ∈ N a2 := adj ha2 ha1 n21.symm d12
  obtain ⟨b2, mb2, nb21⟩ := exists_ne_of_card_two (hN2 ha2) a1
  obtain ⟨hb2, nb22, db2⟩ := hN.mp mb2
  have not0 {x : ℝ²} (hx : x ∈ A) (hx1 : x ≠ a1) (hx4 : x ≠ a4) (hx0 : x ≠ a0)
      (hd : dist x a0 = r) : False := by
    rcases u0 (adj ha0 hx hx0 hd) with h | h
    · exact hx1 h
    · exact hx4 h
  have d23 : dist a2 a3 = r := by
    rcases hcover b2 hb2 with h | h | h | h | h
    · exact (not0 ha2 n21 n24 n20 (h ▸ db2)).elim
    · exact (nb21 h).elim
    · exact (nb22 h).elim
    · exact h ▸ db2
    · exfalso
      obtain ⟨x, hx⟩ : (N a3).Nonempty := Finset.card_pos.mp (by rw [hN2 ha3]; norm_num)
      obtain ⟨hxA, nx3, dx⟩ := hN.mp hx
      rcases hcover x hxA with hx' | hx' | hx' | hx' | hx'
      · exact not0 ha3 n31 n34 n30 (hx' ▸ dx)
      · rcases u1 (adj ha1 ha3 n31 (hx' ▸ dx)) with h' | h'
        · exact n30 h'
        · exact n32 h'
      · rcases eq_or_eq_of_card_le_two (hN2 ha2).le m21 mb2 nb21.symm
          (adj ha2 ha3 n32 (hx' ▸ dx)) with h' | h'
        · exact n31 h'
        · exact n34 (h'.trans h)
      · exact nx3 hx'
      · have m40 : a0 ∈ N a4 := adj ha4 ha0 n40.symm d04
        have m42 : a2 ∈ N a4 := adj ha4 ha2 n24 (h ▸ db2)
        rcases eq_or_eq_of_card_le_two (hN2 ha4).le m40 m42 n20.symm
          (adj ha4 ha3 n34 (hx' ▸ dx)) with h' | h'
        · exact n30 h'
        · exact n32 h'
  have m23 : a3 ∈ N a2 := adj ha2 ha3 n32 (by rw [dist_comm]; exact d23)
  have u2 {x : ℝ²} (hx : x ∈ N a2) : x = a1 ∨ x = a3 :=
    eq_or_eq_of_card_le_two (hN2 ha2).le m21 m23 n31.symm hx
  -- the second neighbour of a3 is a4
  have m32 : a2 ∈ N a3 := adj ha3 ha2 n32.symm d23
  obtain ⟨b3, mb3, nb32⟩ := exists_ne_of_card_two (hN2 ha3) a2
  obtain ⟨hb3, nb33, db3⟩ := hN.mp mb3
  have d34 : dist a3 a4 = r := by
    rcases hcover b3 hb3 with h | h | h | h | h
    · exact (not0 ha3 n31 n34 n30 (h ▸ db3)).elim
    · rcases u1 (adj ha1 ha3 n31 (h ▸ db3)) with h' | h'
      · exact (n30 h').elim
      · exact (n32 h').elim
    · exact (nb32 h).elim
    · exact (nb33 h).elim
    · exact h ▸ db3
  -- the other five pairs are at the larger distance
  have far02 : dist a0 a2 ≠ r := fun hd => not0 ha2 n21 n24 n20 (by rw [dist_comm]; exact hd)
  have far03 : dist a0 a3 ≠ r := fun hd => not0 ha3 n31 n34 n30 (by rw [dist_comm]; exact hd)
  have far13 : dist a1 a3 ≠ r := fun hd => by
    rcases u1 (adj ha1 ha3 n31 (by rw [dist_comm]; exact hd)) with h | h
    · exact n30 h
    · exact n32 h
  have far14 : dist a1 a4 ≠ r := fun hd => by
    rcases u1 (adj ha1 ha4 n14.symm (by rw [dist_comm]; exact hd)) with h | h
    · exact n40 h
    · exact n24 h.symm
  have far24 : dist a2 a4 ≠ r := fun hd => by
    rcases u2 (adj ha2 ha4 n24.symm (by rw [dist_comm]; exact hd)) with h | h
    · exact n14 h.symm
    · exact n34 h.symm
  set t := dist a0 a2 with ht_def
  have ht : t ∈ distanceSet A := dist_mem_distanceSet ha0 ha2 n20.symm
  have other {d : ℝ} (hd : d ∈ distanceSet A) (hdr : d ≠ r) : d = t :=
    (eq_or_eq_of_card_le_two hD' hr ht (Ne.symm far02) hd).resolve_left hdr
  have d03 : dist a0 a3 = t := other (dist_mem_distanceSet ha0 ha3 n30.symm) far03
  have d13 : dist a1 a3 = t := other (dist_mem_distanceSet ha1 ha3 n31.symm) far13
  have d14 : dist a1 a4 = t := other (dist_mem_distanceSet ha1 ha4 n14) far14
  have d24 : dist a2 a4 = t := other (dist_mem_distanceSet ha2 ha4 n24) far24
  have hrt : r < t := lt_of_le_of_ne (Finset.min'_le _ _ ht) (Ne.symm far02)
  -- the golden ratio
  have key := trapezoid_relation (a0 0) (a0 1) (a1 0) (a1 1) (a2 0) (a2 1) (a3 0) (a3 1)
    (r ^ 2) (t ^ 2) (by rw [← dist_sq_eq, d01]) (by rw [← dist_sq_eq, d12])
    (by rw [← dist_sq_eq, d23]) (by rw [← dist_sq_eq])
    (by rw [← dist_sq_eq, d13]) (by rw [← dist_sq_eq, d03])
  have htφ := eq_goldenRatio_mul hrpos hrt key
  refine ⟨![a0, a1, a2, a3, a4], r, hrpos, ?_, ?_⟩
  · ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> assumption
    · intro hx
      rcases hcover x hx with rfl | rfl | rfl | rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩]
  · exact isPentagon_of_cycle d01 d12 d23 d34 (by rw [dist_comm]; exact d04)
      htφ (d03.trans htφ) (d13.trans htφ) (d14.trans htφ) (d24.trans htφ)

/-- Two pentagon labellings differ by a similarity of the plane. -/
lemma dilationEquivSimilar_of_isPentagon {v w : Fin 5 → ℝ²} {s s' : ℝ} (hs : 0 < s)
    (hs' : 0 < s') (hv : IsPentagon v s) (hw : IsPentagon w s') :
    DilationEquivSimilar (Finset.univ.image v) (Finset.univ.image w) := by
  have hr : 0 < s' / s := div_pos hs' hs
  let d : ℝ² ≃ᵈ ℝ² := DilationEquiv.smulTorsor (0 : ℝ²) hr.ne'
  have hd (x y : ℝ²) : dist (d x) (d y) = s' / s * dist x y := by
    simp [d, dist_eq_norm, ← smul_sub, norm_smul_of_nonneg hr.le]
  obtain ⟨f, hf⟩ := exists_isometryEquiv_of_dist_eq_on_finset Finset.univ
    (fun i => d (v i)) w (fun i _ j _ => by
      rw [hd, hv i j, hw i j]
      field_simp)
  refine ⟨d.trans f.toDilationEquiv, Set.ext fun y => ⟨?_, ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    change f (d (v i)) ∈ Finset.univ.image w
    rw [hf i (Finset.mem_univ _)]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨v i, Finset.mem_image_of_mem _ (Finset.mem_univ _), hf i (Finset.mem_univ _)⟩

/-- Erdős #91 for `n = 5`: any two optimal five-point sets are similar (Kovács). -/
theorem uniqueMinimizer_five : UniqueMinimizer 5 := by
  intro A B hA hB
  have h2 : ∀ {C : Finset ℝ²}, IsOptimal C 5 → distinctDistances C ≤ 2 := fun hC => by
    rw [hC.2, minimalDistinctDistances_five]
  obtain ⟨v, s, hs, rfl, hv⟩ := exists_isPentagon hA.1 (h2 hA)
  obtain ⟨w, s', hs', rfl, hw⟩ := exists_isPentagon hB.1 (h2 hB)
  exact dilationEquivSimilar_of_isPentagon hs hs' hv hw

end ErdosSwarm.Erdos91

import FormalConjectures.ErdosProblems.«506»

/-!
# Erdős #506: eight points determining fewer than `C(7, 2)` circles

Formal Conjectures states `erdos_506.variants.segre_n_eq_eight`: some set of 8 points of the
plane, not all on a line and not all on a circle, determines fewer than `C(7, 2) = 21` circles.
The upstream docstring cites Segre's cube projection. We use Elliott's extremal configuration
instead: the origin together with 7 points of the unit circle, among them the three antipodal
pairs `±(1, 0)`, `±(0, 1)` and `±(3/5, 4/5)`, plus `(4/5, 3/5)`.

A circle through three of the seven circle points is the unit circle. Any other circle through
at least three of the eight points contains the origin and exactly two circle points `a, b`, and
it is determined by them. No circle contains `0`, `a` and `-a` (parallelogram law), so `{a, b}`
is not an antipodal pair. Hence the circles inject into the 18 non-antipodal pairs together with
the full index set (the unit circle), so there are at most `19 < 21` of them.
-/

namespace ErdosSwarm.Erdos506

open EuclideanGeometry _root_.Erdos506
open scoped EuclideanGeometry

/-- First coordinates of the seven circle points. -/
def px : Fin 7 → ℚ := ![1, -1, 0, 0, 3 / 5, -3 / 5, 4 / 5]

/-- Second coordinates of the seven circle points. -/
def py : Fin 7 → ℚ := ![0, 0, 1, -1, 4 / 5, -4 / 5, 3 / 5]

/-- The seven points of the unit circle. -/
noncomputable def pt (i : Fin 7) : ℝ² := !₂[(px i : ℝ), (py i : ℝ)]

/-- The eight points: the origin and the seven circle points. -/
noncomputable def P : Finset ℝ² := insert 0 (Finset.univ.image pt)

/-- The unit circle. -/
noncomputable def U : Sphere ℝ² := ⟨0, 1⟩

theorem px_sq_add_py_sq (i : Fin 7) : px i ^ 2 + py i ^ 2 = 1 := by
  fin_cases i <;> norm_num [px, py]

theorem norm_pt (i : Fin 7) : ‖pt i‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simp only [pt, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  exact_mod_cast px_sq_add_py_sq i

theorem pt_mem_U (i : Fin 7) : pt i ∈ U := by
  rw [mem_sphere, U, dist_zero_right, norm_pt]

theorem zero_not_mem_U : (0 : ℝ²) ∉ U := by
  rw [mem_sphere, U, dist_self]
  exact zero_ne_one

theorem pt_ne_zero (i : Fin 7) : pt i ≠ 0 := fun h => by
  have := norm_pt i
  rw [h, norm_zero] at this
  exact zero_ne_one this

theorem pt_injective : Function.Injective pt := by
  intro i j h
  have h0 : (px i : ℝ) = px j := by
    simpa [pt] using congrArg (fun p : ℝ² => p 0) h
  have h1 : (py i : ℝ) = py j := by
    simpa [pt] using congrArg (fun p : ℝ² => p 1) h
  have key : ∀ i j : Fin 7, px i = px j → py i = py j → i = j := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [px, py]
  exact key i j (by exact_mod_cast h0) (by exact_mod_cast h1)

/-- In the plane, two circles through the same three distinct points are equal. -/
theorem sphere_eq_of_three {s t : Sphere ℝ²} {a b c : ℝ²} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (ha' : a ∈ t) (hb' : b ∈ t)
    (hc' : c ∈ t) : s = t := by
  by_contra h
  rcases eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two finrank_euclideanSpace_fin h hab
    ha hb hc ha' hb' hc' with h | h
  · exact hac h.symm
  · exact hbc h.symm

/-- No circle passes through the origin and two antipodal points `a`, `-a` with `a ≠ 0`. -/
theorem not_antipodal {s : Sphere ℝ²} {a b : ℝ²} (ha : a ≠ 0) (hab : a + b = 0)
    (h0 : (0 : ℝ²) ∈ s) (h1 : a ∈ s) (h2 : b ∈ s) : False := by
  have hb : b = -a := eq_neg_of_add_eq_zero_right hab
  subst hb
  rw [mem_sphere, dist_eq_norm] at h0 h1 h2
  have hp := parallelogram_law_with_norm ℝ a (-s.center)
  have e1 : a + -s.center = a - s.center := (sub_eq_add_neg _ _).symm
  have e2 : ‖a - -s.center‖ = ‖-a - s.center‖ := by
    rw [← norm_neg]
    congr 1
    abel
  have e3 : ‖-s.center‖ = ‖0 - s.center‖ := by simp
  rw [e1, e2, e3, h0, h1, h2] at hp
  have h3 : ‖a‖ * ‖a‖ = 0 := by linarith
  exact ha (norm_eq_zero.1 (mul_self_eq_zero.1 h3))

theorem pt_add_pt_01 : pt 0 + pt 1 = 0 := by
  ext i; fin_cases i <;> simp [pt, px, py]

theorem pt_add_pt_23 : pt 2 + pt 3 = 0 := by
  ext i; fin_cases i <;> simp [pt, px, py]

theorem pt_add_pt_45 : pt 4 + pt 5 = 0 := by
  ext i; fin_cases i <;> simp [pt, px, py] <;> norm_num

open Classical in
/-- The indices of the circle points on `s`. -/
noncomputable def idx (s : Sphere ℝ²) : Finset (Fin 7) := Finset.univ.filter fun i => pt i ∈ s

theorem mem_idx {s : Sphere ℝ²} {i : Fin 7} : i ∈ idx s ↔ pt i ∈ s := by
  classical
  simp [idx]

theorem mem_P {p : ℝ²} : p ∈ (P : Set ℝ²) ↔ p = 0 ∨ ∃ i, pt i = p := by
  simp [P]

open Classical in
/-- The points of `P` on `s` number at most one more than the circle points on `s`, and no more
than those when the origin is not on `s`. -/
theorem ncard_le (s : Sphere ℝ²) :
    {p ∈ (P : Set ℝ²) | p ∈ s}.ncard ≤ (if (0 : ℝ²) ∈ s then 1 else 0) + (idx s).card := by
  classical
  have hsub : {p ∈ (P : Set ℝ²) | p ∈ s} ⊆
      (((if (0 : ℝ²) ∈ s then {0} else ∅) ∪ (idx s).image pt : Finset ℝ²) : Set ℝ²) := by
    intro p ⟨hp, hps⟩
    rcases mem_P.1 hp with rfl | ⟨i, rfl⟩
    · simp [hps]
    · simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_image]
      exact Or.inr ⟨i, mem_idx.2 hps, rfl⟩
  refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  refine (Finset.card_union_le _ _).trans (add_le_add ?_ Finset.card_image_le)
  split_ifs <;> simp

/-- Three distinct indices on `s` force `s` to be the unit circle. -/
theorem eq_U_of_two_lt {s : Sphere ℝ²} (h : 2 < (idx s).card) : s = U := by
  obtain ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩ := Finset.two_lt_card.1 h
  rw [mem_idx] at hi hj hk
  exact sphere_eq_of_three (pt_injective.ne hij) (pt_injective.ne hik) (pt_injective.ne hjk)
    hi hj hk (pt_mem_U i) (pt_mem_U j) (pt_mem_U k)

theorem idx_U : idx U = Finset.univ := by
  ext i
  simp [mem_idx, pt_mem_U]

/-- The circles of `P`: the unit circle, or a circle through the origin and exactly two circle
points. -/
theorem idx_cases {s : Sphere ℝ²} (hs : 3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard) :
    s = U ∨ ((0 : ℝ²) ∈ s ∧ (idx s).card = 2) := by
  by_cases h3 : 2 < (idx s).card
  · exact Or.inl (eq_U_of_two_lt h3)
  · right
    have hle := ncard_le s
    by_cases h0 : (0 : ℝ²) ∈ s
    · rw [if_pos h0] at hle
      exact ⟨h0, by omega⟩
    · rw [if_neg h0] at hle
      omega

/-- The 18 non-antipodal pairs of indices, and the full index set. -/
def targets : Finset (Finset (Fin 7)) :=
  insert Finset.univ (Finset.univ.filter fun J : Finset (Fin 7) =>
    J.card = 2 ∧ J ≠ {0, 1} ∧ J ≠ {2, 3} ∧ J ≠ {4, 5})

theorem card_targets : targets.card = 19 := by decide

theorem idx_mem_targets {s : Sphere ℝ²} (hs : 3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard) :
    idx s ∈ targets := by
  rcases idx_cases hs with rfl | ⟨h0, h2⟩
  · rw [idx_U]
    exact Finset.mem_insert_self _ _
  · refine Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, h2, ?_, ?_, ?_⟩)
    · intro h
      exact not_antipodal (pt_ne_zero 0) pt_add_pt_01 h0 (mem_idx.1 (by rw [h]; simp))
        (mem_idx.1 (by rw [h]; simp))
    · intro h
      exact not_antipodal (pt_ne_zero 2) pt_add_pt_23 h0 (mem_idx.1 (by rw [h]; simp))
        (mem_idx.1 (by rw [h]; simp))
    · intro h
      exact not_antipodal (pt_ne_zero 4) pt_add_pt_45 h0 (mem_idx.1 (by rw [h]; simp))
        (mem_idx.1 (by rw [h]; simp))

theorem idx_injOn :
    Set.InjOn idx {s : Sphere ℝ² | 3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard} := by
  intro s hs t ht hst
  rcases idx_cases hs with rfl | ⟨hs0, hs2⟩
  · have : 2 < (idx t).card := by rw [← hst, idx_U]; decide
    exact (eq_U_of_two_lt this).symm
  · obtain ⟨i, j, hij, hidx⟩ := Finset.card_eq_two.1 hs2
    have hi : i ∈ idx s := by rw [hidx]; simp
    have hj : j ∈ idx s := by rw [hidx]; simp
    have hi' : i ∈ idx t := hst ▸ hi
    have hj' : j ∈ idx t := hst ▸ hj
    rcases idx_cases ht with rfl | ⟨ht0, -⟩
    · rw [idx_U] at hst
      rw [hst] at hs2
      exact absurd hs2 (by decide)
    · exact sphere_eq_of_three (pt_ne_zero i).symm (pt_ne_zero j).symm (pt_injective.ne hij)
        hs0 (mem_idx.1 hi) (mem_idx.1 hj) ht0 (mem_idx.1 hi') (mem_idx.1 hj')

theorem numCircles_P : numCircles (P : Set ℝ²) ≤ 19 := by
  unfold numCircles
  calc _ ≤ (targets : Set (Finset (Fin 7))).ncard :=
        Set.ncard_le_ncard_of_injOn idx (fun s hs => idx_mem_targets hs) idx_injOn
          (Finset.finite_toSet _)
    _ = 19 := by rw [Set.ncard_coe_finset, card_targets]

theorem card_P : P.card = 8 := by
  rw [P, Finset.card_insert_of_notMem, Finset.card_image_of_injective _ pt_injective]
  · rfl
  · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact pt_ne_zero

theorem not_cospherical_P : ¬ Cospherical (P : Set ℝ²) := by
  rintro ⟨c, r, h⟩
  have hmem : ∀ p ∈ (P : Set ℝ²), p ∈ (⟨c, r⟩ : Sphere ℝ²) := fun p hp => mem_sphere.2 (h p hp)
  have hpt : ∀ i, pt i ∈ (⟨c, r⟩ : Sphere ℝ²) := fun i => hmem _ (mem_P.2 (Or.inr ⟨i, rfl⟩))
  have hU : (⟨c, r⟩ : Sphere ℝ²) = U :=
    sphere_eq_of_three (pt_injective.ne (by decide : (0 : Fin 7) ≠ 2))
      (pt_injective.ne (by decide : (0 : Fin 7) ≠ 4)) (pt_injective.ne (by decide : (2 : Fin 7) ≠ 4))
      (hpt 0) (hpt 2) (hpt 4) (pt_mem_U 0) (pt_mem_U 2) (pt_mem_U 4)
  exact zero_not_mem_U (hU ▸ hmem 0 (mem_P.2 (Or.inl rfl)))

theorem not_collinear_P : ¬ Collinear ℝ (P : Set ℝ²) := by
  intro h
  have hsub : ({pt 0, pt 2, pt 4} : Set ℝ²) ⊆ (P : Set ℝ²) := by
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl <;> exact mem_P.2 (Or.inr ⟨_, rfl⟩)
  have hcos : Cospherical ({pt 0, pt 2, pt 4} : Set ℝ²) := by
    refine ⟨0, 1, fun p hp => ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl <;> rw [dist_zero_right, norm_pt]
  have hind := hcos.affineIndependent_of_ne (pt_injective.ne (by decide : (0 : Fin 7) ≠ 2))
    (pt_injective.ne (by decide : (0 : Fin 7) ≠ 4)) (pt_injective.ne (by decide : (2 : Fin 7) ≠ 4))
  exact (affineIndependent_iff_not_collinear_set.1 hind) (h.subset hsub)

/-- `erdos_506.variants.segre_n_eq_eight`: some 8 points, not all on a line and not all on a
circle, determine fewer than `C(7, 2) = 21` circles (here at most 19). -/
theorem segre_n_eq_eight : type_of% @_root_.Erdos506.erdos_506.variants.segre_n_eq_eight :=
  ⟨P, card_P, not_collinear_P, not_cospherical_P, by
    have := numCircles_P
    have h21 : (8 - 1).choose 2 = 21 := by decide
    omega⟩

end ErdosSwarm.Erdos506

import FormalConjectures.ErdosProblems.«1070»

/-!
# Erdős #1070: the Moser spindle bound `f (7 * m) ≤ 2 * m`

We place `m` translated copies of the Moser spindle (7 points, 11 unit distances, every
3 of its points contain a unit distance) along the `x`-axis, `10` apart. An independent set
of the unit distance graph meets each copy in at most `2` points.

Coordinates, with `s3 = √3`, `s11 = √11`: the first rhombus is
`A = (0,0)`, `B = (1,0)`, `C = (1/2, s3/2)`, `T = (3/2, s3/2)`; the second is its rotation about
`A` by the angle `φ` with `cos φ = 5/6`, `sin φ = s11/6`, which puts `T'` at distance `1` from `T`.
-/

namespace ErdosSwarm.Erdos1070

open EuclideanGeometry

noncomputable section

/-- `x`-coordinates of the spindle's points. -/
def sx (s3 s11 : ℝ) : Fin 7 → ℝ :=
  ![0, 1, 1/2, 3/2, 5/6, 5/12 - s3 * s11 / 12, 15/12 - s3 * s11 / 12]

/-- `y`-coordinates of the spindle's points. -/
def sy (s3 s11 : ℝ) : Fin 7 → ℝ :=
  ![0, 0, s3/2, s3/2, s11/6, s11/12 + 5 * s3 / 12, 3 * s11 / 12 + 5 * s3 / 12]

/-- The spindle's edges (unit distances). -/
def E : Fin 7 → Fin 7 → Bool := fun a b =>
  decide ((a.val, b.val) ∈ ([(0,1),(0,2),(1,2),(1,3),(2,3),(0,4),(0,5),(4,5),(4,6),(5,6),(3,6)] :
    List (ℕ × ℕ)))

theorem E_indep (T : Finset (Fin 7)) (h : ∀ a ∈ T, ∀ b ∈ T, E a b = false) : T.card ≤ 2 := by
  revert h; revert T; decide +kernel

theorem E_dist (a b : Fin 7) (h : E a b = true) :
    (sx √3 √11 a - sx √3 √11 b) ^ 2 + (sy √3 √11 a - sy √3 √11 b) ^ 2 = 1 := by
  have h3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h11 : (√11) ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  have h311 : (√3) ^ 2 * (√11) ^ 2 = 33 := by rw [h3, h11]; norm_num
  fin_cases a <;> fin_cases b <;> simp [E] at h <;> simp [sx, sy] <;> ring_nf <;>
    first
    | (simp; done)
    | linarith [h3, h11, h311]

theorem s3_bounds : 1.73 < √3 ∧ √3 < 1.74 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem s11_bounds : 3.31 < √11 ∧ √11 < 3.32 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem s33_bounds : 5.72 < √3 * √11 ∧ √3 * √11 < 5.78 := by
  obtain ⟨a, b⟩ := s3_bounds
  obtain ⟨c, d⟩ := s11_bounds
  constructor <;> nlinarith

theorem sx_bounds (j : Fin 7) : -1 < sx √3 √11 j ∧ sx √3 √11 j < 2 := by
  obtain ⟨a, b⟩ := s33_bounds
  fin_cases j <;> simp [sx] <;> constructor <;> linarith

theorem sx_injective : Function.Injective (sx √3 √11) := by
  obtain ⟨c, d⟩ := s33_bounds
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | (simp [sx] at h <;> linarith)

/-- Copy `i` of the spindle, point `j`. -/
def P (i : ℕ) (j : Fin 7) : ℝ² := !₂[10 * i + sx √3 √11 j, sy √3 √11 j]

theorem dist_P (i : ℕ) (a b : Fin 7) (h : E a b = true) : dist (P i a) (P i b) = 1 := by
  rw [EuclideanSpace.dist_eq]
  simp only [Fin.sum_univ_two, P, Real.dist_eq, sq_abs]
  simp only [Matrix.cons_val_zero,
    Matrix.cons_val_one]
  have := E_dist a b h
  rw [show (10 * (i : ℝ) + sx √3 √11 a - (10 * i + sx √3 √11 b)) = sx √3 √11 a - sx √3 √11 b by
    ring, this, Real.sqrt_one]

theorem P_injective (m : ℕ) : Function.Injective (fun q : Fin m × Fin 7 => P q.1 q.2) := by
  rintro ⟨i, a⟩ ⟨k, b⟩ h
  have hx := congrArg (fun v : ℝ² => v 0) h
  simp only [P, PiLp.toLp_apply, Matrix.cons_val_zero] at hx
  have ha := sx_bounds a
  have hb := sx_bounds b
  have hik : (i : ℕ) = k := by
    have h1 : (i : ℝ) < k + 1 := by linarith
    have h2 : (k : ℝ) < i + 1 := by linarith
    have h1' : (i : ℕ) < k + 1 := by exact_mod_cast h1
    have h2' : (k : ℕ) < i + 1 := by exact_mod_cast h2
    omega
  have hik' : i = k := Fin.ext hik
  subst hik'
  have : a = b := sx_injective (by linarith)
  subst this
  rfl

theorem moser_spindle (m : ℕ) : _root_.Erdos1070.f (7 * m) ≤ 2 * m := by
  classical
  set X : Finset ℝ² := (Finset.univ : Finset (Fin m × Fin 7)).image (fun q => P q.1 q.2) with hX
  have hcard : X.card = 7 * m := by
    rw [hX, Finset.card_image_of_injective _ (P_injective m)]
    simp [mul_comm]
  refine csSup_le ⟨0, fun _ _ => Nat.zero_le _⟩ ?_
  intro k hk
  refine (hk X hcard).trans ?_
  obtain ⟨s, hs⟩ := (SimpleGraph.UnitDistancePlaneGraph (X : Set ℝ²)).exists_isNIndepSet_indepNum
  rw [← hs.card_eq]
  set S0 : Finset ℝ² := s.map (Function.Embedding.subtype _) with hS0
  have h1 : s.card = S0.card := (Finset.card_map _).symm
  have hsub : S0 ⊆ (Finset.univ.filter (fun q : Fin m × Fin 7 => P q.1 q.2 ∈ S0)).image
      (fun q => P q.1 q.2) := by
    intro x hx
    have hxX : x ∈ X := by
      obtain ⟨y, -, rfl⟩ := Finset.mem_map.mp hx
      exact y.2
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hxX
    exact Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
  have hfib : ∀ i : Fin m,
      (Finset.univ.filter (fun j : Fin 7 => P i j ∈ S0)).card ≤ 2 := by
    intro i
    apply E_indep
    intro a ha b hb
    by_contra hab
    simp only [Bool.not_eq_false] at hab
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    obtain ⟨ya, hya, hyae⟩ := Finset.mem_map.mp ha'
    obtain ⟨yb, hyb, hybe⟩ := Finset.mem_map.mp hb'
    have hd : dist (P i a) (P i b) = 1 := dist_P i a b hab
    have hne : ya ≠ yb := by
      intro heq
      have : P i a = P i b := by
        rw [← hyae, ← hybe, heq]
      rw [this, dist_self] at hd
      exact zero_ne_one hd
    apply hs.isIndepSet hya hyb hne
    change dist ya yb = 1
    rw [Subtype.dist_eq]
    simp only [Function.Embedding.subtype_apply] at hyae hybe
    rw [hyae, hybe]
    exact hd
  rw [h1]
  calc S0.card ≤ _ := Finset.card_le_card hsub
    _ ≤ (Finset.univ.filter (fun q : Fin m × Fin 7 => P q.1 q.2 ∈ S0)).card :=
        Finset.card_image_le
    _ = ∑ i : Fin m, (Finset.univ.filter (fun j : Fin 7 => P i j ∈ S0)).card := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
        simp only [Finset.card_filter]
    _ ≤ ∑ _i : Fin m, 2 := Finset.sum_le_sum (fun i _ => hfib i)
    _ = 2 * m := by simp [mul_comm]

end

end ErdosSwarm.Erdos1070

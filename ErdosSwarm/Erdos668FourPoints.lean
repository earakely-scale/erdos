import FormalConjectures.ErdosProblems.«668»

/-!
# Erdős Problem 668: the four-point unit-distance maximiser

Formal Conjectures states `erdos_668.variants.four_points`: two unit equilateral triangles `abc`
and `bcd` glued along `bc` are, up to isometry, the only four points of the plane with
`maxUnitDistances 4` unit distances. FC's `four_points_implies_parts_ii` turns this into
`erdos_668.parts.ii` (for `n = 4` all maximisers are congruent).

* Four points are never pairwise at distance `1` (`not_four_unit`): the Gram matrix of
  `y - x, z - x, w - x` would be `[[1, ½, ½], [½, 1, ½], [½, ½, 1]]`, with determinant `½ ≠ 0`,
  while three vectors of `ℝ²` have a singular Gram matrix. So `unitDistNum ≤ 5` on four points,
  the rhombus attains `5`, and `maxUnitDistances 4 = 5`.
* With five unit pairs, exactly one pair `p s` is not unit (two missing pairs leave at most `4`).
  Put `e = r - q`, `e⊥` its rotation by `π/2`. Both `p - q` and `s - q` are `e/2 ± (√3/2) e⊥`
  (`apex_coord`), with opposite signs since `p ≠ s`. The rigid motion
  `z ↦ q + z₀ e + σ z₁ e⊥` (`rig`) sends `a, b, c, d` to `p, q, r, s` (`exists_rig`).
* Isometries preserve distances, so every isometric image of the rhombus has `5` unit pairs.
-/

namespace ErdosSwarm.Erdos668

open Erdos90
open scoped EuclideanGeometry

noncomputable section

lemma dist_eq_one_iff (p q : ℝ²) : dist p q = 1 ↔ (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 = 1 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs,
    Real.sqrt_eq_one]

/-- Three unit vectors of the plane never have pairwise unit differences: their Gram matrix
would be `[[1, ½, ½], [½, 1, ½], [½, ½, 1]]`, whose determinant `½` is not `0`. -/
lemma not_three_unit {u0 u1 v0 v1 t0 t1 : ℝ} (hu : u0 ^ 2 + u1 ^ 2 = 1)
    (hv : v0 ^ 2 + v1 ^ 2 = 1) (ht : t0 ^ 2 + t1 ^ 2 = 1)
    (huv : (u0 - v0) ^ 2 + (u1 - v1) ^ 2 = 1) (hut : (u0 - t0) ^ 2 + (u1 - t1) ^ 2 = 1)
    (hvt : (v0 - t0) ^ 2 + (v1 - t1) ^ 2 = 1) : False := by
  have huu : u0 * u0 + u1 * u1 = 1 := by linear_combination hu
  have hvv : v0 * v0 + v1 * v1 = 1 := by linear_combination hv
  have htt : t0 * t0 + t1 * t1 = 1 := by linear_combination ht
  have e1 : u0 * v0 + u1 * v1 = 1 / 2 := by linear_combination (hu + hv - huv) / 2
  have e2 : u0 * t0 + u1 * t1 = 1 / 2 := by linear_combination (hu + ht - hut) / 2
  have e3 : v0 * t0 + v1 * t1 = 1 / 2 := by linear_combination (hv + ht - hvt) / 2
  have key : (u0 * u0 + u1 * u1) * ((v0 * v0 + v1 * v1) * (t0 * t0 + t1 * t1) -
        (v0 * t0 + v1 * t1) * (v0 * t0 + v1 * t1)) -
      (u0 * v0 + u1 * v1) * ((u0 * v0 + u1 * v1) * (t0 * t0 + t1 * t1) -
        (v0 * t0 + v1 * t1) * (u0 * t0 + u1 * t1)) +
      (u0 * t0 + u1 * t1) * ((u0 * v0 + u1 * v1) * (v0 * t0 + v1 * t1) -
        (v0 * v0 + v1 * v1) * (u0 * t0 + u1 * t1)) = 0 := by ring
  rw [huu, hvv, htt, e1, e2, e3] at key
  norm_num at key

/-- Four points of the plane are never pairwise at distance `1`. -/
lemma not_four_unit {x y z w : ℝ²} (hxy : dist x y = 1) (hxz : dist x z = 1)
    (hxw : dist x w = 1) (hyz : dist y z = 1) (hyw : dist y w = 1) (hzw : dist z w = 1) :
    False := by
  rw [dist_eq_one_iff] at hxy hxz hxw hyz hyw hzw
  exact not_three_unit (u0 := y 0 - x 0) (u1 := y 1 - x 1) (v0 := z 0 - x 0) (v1 := z 1 - x 1)
    (t0 := w 0 - x 0) (t1 := w 1 - x 1) (by linear_combination hxy) (by linear_combination hxz)
    (by linear_combination hxw) (by linear_combination hyz) (by linear_combination hyw)
    (by linear_combination hzw)

/-- A unit vector `w` at distance `1` from the unit vector `e` has `w · e = ½` and
`(w × e)² = ¾`. -/
lemma apex_coord {w0 w1 e0 e1 : ℝ} (he : e0 ^ 2 + e1 ^ 2 = 1) (hw : w0 ^ 2 + w1 ^ 2 = 1)
    (hwe : (w0 - e0) ^ 2 + (w1 - e1) ^ 2 = 1) :
    w0 * e0 + w1 * e1 = 1 / 2 ∧ (w1 * e0 - w0 * e1) ^ 2 = 3 / 4 := by
  have h1 : w0 * e0 + w1 * e1 = 1 / 2 := by linear_combination (hw + he - hwe) / 2
  refine ⟨h1, ?_⟩
  have h2 : (w0 * e0 + w1 * e1) ^ 2 + (w1 * e0 - w0 * e1) ^ 2 =
      (w0 ^ 2 + w1 ^ 2) * (e0 ^ 2 + e1 ^ 2) := by ring
  rw [h1, hw, he] at h2
  linarith

/-- The rigid motion `z ↦ q + z₀ e + σ z₁ e⊥` for a unit vector `e` and a sign `σ`. -/
def rig (q : ℝ²) (e0 e1 σ : ℝ) (he : e0 ^ 2 + e1 ^ 2 = 1) (hσ : σ ^ 2 = 1) : ℝ² ≃ᵢ ℝ² where
  toFun z := !₂[q 0 + (z 0 * e0 - σ * z 1 * e1), q 1 + (z 0 * e1 + σ * z 1 * e0)]
  invFun y := !₂[(y 0 - q 0) * e0 + (y 1 - q 1) * e1, σ * ((y 1 - q 1) * e0 - (y 0 - q 0) * e1)]
  left_inv z := by
    ext i
    fin_cases i
    · simp
      linear_combination z 0 * he
    · simp
      linear_combination σ ^ 2 * z 1 * he + z 1 * hσ
  right_inv y := by
    ext i
    fin_cases i
    · simp
      linear_combination (y 0 - q 0) * he + ((y 0 - q 0) * e1 ^ 2 - e0 * e1 * (y 1 - q 1)) * hσ
    · simp
      linear_combination (y 1 - q 1) * he + ((y 1 - q 1) * e0 ^ 2 - (y 0 - q 0) * e0 * e1) * hσ
  isometry_toFun := Isometry.of_dist_eq fun x y => by
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
    congr 1
    simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]
    linear_combination ((x 0 - y 0) ^ 2 + σ ^ 2 * (x 1 - y 1) ^ 2) * he + (x 1 - y 1) ^ 2 * hσ

lemma rig_apex (q : ℝ²) {e0 e1 σ : ℝ} (he : e0 ^ 2 + e1 ^ 2 = 1) (hσ : σ ^ 2 = 1) {p : ℝ²}
    {t : ℝ} (hα : (p 0 - q 0) * e0 + (p 1 - q 1) * e1 = 1 / 2)
    (hβ : σ * t = (p 1 - q 1) * e0 - (p 0 - q 0) * e1) :
    rig q e0 e1 σ he hσ !₂[1 / 2, t] = p := by
  ext i
  fin_cases i
  · simp [rig]
    linear_combination (-e1) * hβ - e0 * hα + (p 0 - q 0) * he
  · simp [rig]
    linear_combination e0 * hβ - e1 * hα + (p 1 - q 1) * he

lemma rig_zero (q : ℝ²) {e0 e1 σ : ℝ} (he : e0 ^ 2 + e1 ^ 2 = 1) (hσ : σ ^ 2 = 1) :
    rig q e0 e1 σ he hσ !₂[0, 0] = q := by
  ext i
  fin_cases i <;> simp [rig]

lemma rig_one (q r : ℝ²) (he : (r 0 - q 0) ^ 2 + (r 1 - q 1) ^ 2 = 1) {σ : ℝ} (hσ : σ ^ 2 = 1) :
    rig q (r 0 - q 0) (r 1 - q 1) σ he hσ !₂[1, 0] = r := by
  ext i
  fin_cases i <;> simp [rig]

/-- The four vertices of the unit rhombus: `b, c` are the shared edge. -/
def a : ℝ² := !₂[1 / 2, √3 / 2]
def b : ℝ² := !₂[0, 0]
def c : ℝ² := !₂[1, 0]
def d : ℝ² := !₂[1 / 2, -(√3 / 2)]

lemma sq_eq_three_quarters {β : ℝ} (h : β ^ 2 = 3 / 4) : β = √3 / 2 ∨ β = -(√3 / 2) := by
  have h3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have : (β - √3 / 2) * (β + √3 / 2) = 0 := by linear_combination h - h3 / 4
  rcases mul_eq_zero.1 this with h | h
  · left; linarith
  · right; linarith

/-- Two points `p ≠ s`, each at distance `1` from both ends of a unit segment `qr`, are the image
of the unit rhombus `a, b, c, d` under an isometry. -/
lemma exists_rig {p q r s : ℝ²} (hqr : dist q r = 1) (hpq : dist p q = 1) (hpr : dist p r = 1)
    (hsq : dist s q = 1) (hsr : dist s r = 1) (hps : p ≠ s) :
    ∃ f : ℝ² ≃ᵢ ℝ², f a = p ∧ f b = q ∧ f c = r ∧ f d = s := by
  rw [dist_eq_one_iff] at hqr hpq hpr hsq hsr
  have he : (r 0 - q 0) ^ 2 + (r 1 - q 1) ^ 2 = 1 := by linear_combination hqr
  obtain ⟨hαp, hβp⟩ := apex_coord he hpq (by linear_combination hpr)
  obtain ⟨hαs, hβs⟩ := apex_coord he hsq (by linear_combination hsr)
  set e0 := r 0 - q 0 with he0
  set e1 := r 1 - q 1 with he1
  have hne : (p 1 - q 1) * e0 - (p 0 - q 0) * e1 ≠ (s 1 - q 1) * e0 - (s 0 - q 0) * e1 := by
    intro h
    apply hps
    ext i
    fin_cases i
    · simp
      linear_combination (-e1) * h + e0 * (hαp.trans hαs.symm) - (p 0 - s 0) * he
    · simp
      linear_combination e0 * h + e1 * (hαp.trans hαs.symm) - (p 1 - s 1) * he
  rcases sq_eq_three_quarters hβp with hp | hp <;>
    rcases sq_eq_three_quarters hβs with hs | hs
  · exact absurd (hp.trans hs.symm) hne
  · refine ⟨rig q e0 e1 1 he (by norm_num), rig_apex q he _ hαp (by rw [hp]; ring),
      rig_zero q he _, rig_one q r he _, rig_apex q he _ hαs (by rw [hs]; ring)⟩
  · refine ⟨rig q e0 e1 (-1) he (by norm_num), rig_apex q he _ hαp (by rw [hp]; ring),
      rig_zero q he _, rig_one q r he _, rig_apex q he _ hαs (by rw [hs]; ring)⟩
  · exact absurd (hp.trans hs.symm) hne

open Finset in
lemma dist_out (p : Sym2 ℝ²) {u v : ℝ²} (hp : p = s(u, v)) :
    dist p.out.1 p.out.2 = dist u v := by
  have h : s(p.out.1, p.out.2) = s(u, v) := by rw [← hp]; exact Quot.out_eq p
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, dist_comm]

open Finset in
/-- `unitDistNum S ≤ #T` when `T` contains every unit pair of `S`. -/
lemma unitDistNum_le_card (S : Finset ℝ²) (T : Finset (Sym2 ℝ²))
    (hT : ∀ u ∈ S, ∀ v ∈ S, dist u v = 1 → s(u, v) ∈ T) : unitDistNum S ≤ #T := by
  unfold unitDistNum
  apply Finset.card_le_card
  intro p hp
  rw [Finset.mem_filter] at hp
  obtain ⟨hpS, hd⟩ := hp
  induction p using Sym2.ind with
  | h u v =>
    rw [Finset.mk_mem_sym2_iff] at hpS
    exact hT u hpS.1 v hpS.2 (by rwa [dist_out _ rfl] at hd)

open Finset in
/-- `#T ≤ unitDistNum S` when every element of `T` is a unit pair of `S`. -/
lemma card_le_unitDistNum (S : Finset ℝ²) (T : Finset (Sym2 ℝ²))
    (hT : ∀ p ∈ T, ∃ u ∈ S, ∃ v ∈ S, dist u v = 1 ∧ p = s(u, v)) : #T ≤ unitDistNum S := by
  unfold unitDistNum
  apply Finset.card_le_card
  intro p hp
  obtain ⟨u, hu, v, hv, hd, rfl⟩ := hT p hp
  rw [Finset.mem_filter, Finset.mk_mem_sym2_iff, dist_out _ rfl]
  exact ⟨⟨hu, hv⟩, hd⟩

open Finset in
/-- If the pair `w z` is not at unit distance, `{w, x, y, z}` has at most five unit pairs. -/
lemma unitDistNum_le_five_of (w x y z : ℝ²) (h : dist w z ≠ 1) :
    unitDistNum ({w, x, y, z} : Finset ℝ²) ≤ 5 := by
  refine (unitDistNum_le_card _ {s(w, x), s(w, y), s(x, y), s(x, z), s(y, z)} ?_).trans
    Finset.card_le_five
  intro u hu v hv huv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv ⊢
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
    simp_all [Sym2.eq_swap, dist_comm]

open Finset in
/-- Four points of the plane span at most five unit distances. -/
lemma unitDistNum_le_five {S : Finset ℝ²} (hS : #S = 4) : unitDistNum S ≤ 5 := by
  obtain ⟨w, x, y, z, -, -, -, -, -, -, rfl⟩ := Finset.card_eq_four.1 hS
  by_cases hwz : dist w z = 1
  swap
  · exact unitDistNum_le_five_of w x y z hwz
  by_cases hwy : dist w y = 1
  swap
  · rw [show ({w, x, y, z} : Finset ℝ²) = {w, x, z, y} by rw [Finset.pair_comm y z]]
    exact unitDistNum_le_five_of w x z y hwy
  by_cases hwx : dist w x = 1
  swap
  · rw [show ({w, x, y, z} : Finset ℝ²) = {w, y, z, x} by
      rw [Finset.insert_comm x y, Finset.pair_comm x z]]
    exact unitDistNum_le_five_of w y z x hwx
  by_cases hxy : dist x y = 1
  swap
  · rw [show ({w, x, y, z} : Finset ℝ²) = {x, w, z, y} by
      rw [Finset.insert_comm w x, Finset.pair_comm y z]]
    exact unitDistNum_le_five_of x w z y hxy
  by_cases hxz : dist x z = 1
  swap
  · rw [show ({w, x, y, z} : Finset ℝ²) = {x, w, y, z} by rw [Finset.insert_comm w x]]
    exact unitDistNum_le_five_of x w y z hxz
  by_cases hyz : dist y z = 1
  swap
  · rw [show ({w, x, y, z} : Finset ℝ²) = {y, w, x, z} by
      rw [Finset.insert_comm x y, Finset.insert_comm w y]]
    exact unitDistNum_le_five_of y w x z hyz
  exact (not_four_unit hwx hwy hwz hxy hxz hyz).elim

lemma sqrt3_sq : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)

lemma dist_ab : dist a b = 1 := by
  rw [dist_eq_one_iff]; simp [a, b]; nlinarith [sqrt3_sq]
lemma dist_ac : dist a c = 1 := by
  rw [dist_eq_one_iff]; simp [a, c]; nlinarith [sqrt3_sq]
lemma dist_bc : dist b c = 1 := by
  rw [dist_eq_one_iff]; simp [b, c]
lemma dist_bd : dist b d = 1 := by
  rw [dist_eq_one_iff]; simp [b, d]; nlinarith [sqrt3_sq]
lemma dist_cd : dist c d = 1 := by
  rw [dist_eq_one_iff]; simp [c, d]; nlinarith [sqrt3_sq]
lemma dist_ad_ne : dist a d ≠ 1 := by
  rw [Ne, dist_eq_one_iff]; simp [a, d]

lemma ne_of_dist_one {p q : ℝ²} (h : dist p q = 1) : p ≠ q := by
  rintro rfl; simp at h

lemma a_ne_d : a ≠ d := by
  intro h
  have := congrArg (fun p : ℝ² => p 1) h
  simp [a, d] at this
  nlinarith [Real.sqrt_nonneg 3, sqrt3_sq]

open Finset in
lemma card_abcd : #({a, b, c, d} : Finset ℝ²) = 4 :=
  Finset.card_eq_four.2 ⟨a, b, c, d, ne_of_dist_one dist_ab, ne_of_dist_one dist_ac, a_ne_d,
    ne_of_dist_one dist_bc, ne_of_dist_one dist_bd, ne_of_dist_one dist_cd, rfl⟩

open Finset in
lemma unitDistNum_abcd : unitDistNum ({a, b, c, d} : Finset ℝ²) = 5 := by
  refine le_antisymm (unitDistNum_le_five_of a b c d dist_ad_ne) ?_
  have hab := ne_of_dist_one dist_ab
  have hac := ne_of_dist_one dist_ac
  have hbc := ne_of_dist_one dist_bc
  have hbd := ne_of_dist_one dist_bd
  have hcd := ne_of_dist_one dist_cd
  have had := a_ne_d
  have hT : #({s(a, b), s(a, c), s(b, c), s(b, d), s(c, d)} : Finset (Sym2 ℝ²)) = 5 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] <;>
    simp [hab, hac, hbc, hbd, hcd, had, hab.symm, hbc.symm, hcd.symm]
  rw [← hT]
  apply card_le_unitDistNum
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact ⟨a, by simp, b, by simp, dist_ab, rfl⟩
  · exact ⟨a, by simp, c, by simp, dist_ac, rfl⟩
  · exact ⟨b, by simp, c, by simp, dist_bc, rfl⟩
  · exact ⟨b, by simp, d, by simp, dist_bd, rfl⟩
  · exact ⟨c, by simp, d, by simp, dist_cd, rfl⟩

lemma maxUnitDistances_four : maxUnitDistances 4 = 5 := by
  unfold maxUnitDistances
  refine le_antisymm (csSup_le ⟨5, {a, b, c, d}, card_abcd, unitDistNum_abcd⟩ ?_)
    (le_csSup (unitDistanceCounts_BddAbove 4) ⟨{a, b, c, d}, card_abcd, unitDistNum_abcd⟩)
  rintro _ ⟨S, hS, rfl⟩
  exact unitDistNum_le_five hS

open Finset in
/-- If `w z` is the only pair that may fail, five unit pairs force the other five to be unit. -/
lemma others_unit {w x y z : ℝ²} (h5 : unitDistNum ({w, x, y, z} : Finset ℝ²) = 5)
    (hwz : dist w z ≠ 1) :
    dist w x = 1 ∧ dist w y = 1 ∧ dist x y = 1 ∧ dist x z = 1 ∧ dist y z = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> by_contra hne
  · have := (unitDistNum_le_card ({w, x, y, z} : Finset ℝ²) {s(w, y), s(x, y), s(x, z), s(y, z)} (by
      intro u hu v hv huv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv ⊢
      rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
        simp_all [Sym2.eq_swap, dist_comm])).trans Finset.card_le_four
    omega
  · have := (unitDistNum_le_card ({w, x, y, z} : Finset ℝ²) {s(w, x), s(x, y), s(x, z), s(y, z)} (by
      intro u hu v hv huv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv ⊢
      rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
        simp_all [Sym2.eq_swap, dist_comm])).trans Finset.card_le_four
    omega
  · have := (unitDistNum_le_card ({w, x, y, z} : Finset ℝ²) {s(w, x), s(w, y), s(x, z), s(y, z)} (by
      intro u hu v hv huv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv ⊢
      rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
        simp_all [Sym2.eq_swap, dist_comm])).trans Finset.card_le_four
    omega
  · have := (unitDistNum_le_card ({w, x, y, z} : Finset ℝ²) {s(w, x), s(w, y), s(x, y), s(y, z)} (by
      intro u hu v hv huv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv ⊢
      rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
        simp_all [Sym2.eq_swap, dist_comm])).trans Finset.card_le_four
    omega
  · have := (unitDistNum_le_card ({w, x, y, z} : Finset ℝ²) {s(w, x), s(w, y), s(x, y), s(x, z)} (by
      intro u hu v hv huv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv ⊢
      rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
        simp_all [Sym2.eq_swap, dist_comm])).trans Finset.card_le_four
    omega

lemma image_abcd (f : ℝ² ≃ᵢ ℝ²) :
    f '' {a, b, c, d} = (({f a, f b, f c, f d} : Finset ℝ²) : Set ℝ²) := by
  simp [Set.image_insert_eq]

open Finset in
/-- Five unit pairs among `w, x, y, z` with `w z` not unit: an isometric copy of the rhombus. -/
lemma exists_image_of {w x y z : ℝ²} (hwz' : w ≠ z)
    (h5 : unitDistNum ({w, x, y, z} : Finset ℝ²) = 5) (hwz : dist w z ≠ 1) :
    ∃ f : ℝ² ≃ᵢ ℝ², f '' {a, b, c, d} = (({w, x, y, z} : Finset ℝ²) : Set ℝ²) := by
  obtain ⟨hwx, hwy, hxy, hxz, hyz⟩ := others_unit h5 hwz
  obtain ⟨f, hfa, hfb, hfc, hfd⟩ := exists_rig hxy hwx hwy (by rwa [dist_comm]) (by rwa [dist_comm])
    hwz'
  exact ⟨f, by rw [image_abcd, hfa, hfb, hfc, hfd]⟩

open Finset in
/-- Four points with five unit pairs are an isometric copy of the rhombus. -/
lemma exists_image {B : Finset ℝ²} (hB : #B = 4) (h5 : unitDistNum B = 5) :
    ∃ f : ℝ² ≃ᵢ ℝ², f '' {a, b, c, d} = (B : Set ℝ²) := by
  obtain ⟨w, x, y, z, hwx', hwy', hwz', hxy', hxz', hyz', rfl⟩ := Finset.card_eq_four.1 hB
  by_cases hwz : dist w z = 1
  swap
  · exact exists_image_of hwz' h5 hwz
  by_cases hwy : dist w y = 1
  swap
  · rw [show ({w, x, y, z} : Finset ℝ²) = {w, x, z, y} by rw [Finset.pair_comm y z]] at h5 ⊢
    exact exists_image_of hwy' h5 hwy
  by_cases hwx : dist w x = 1
  swap
  · rw [show ({w, x, y, z} : Finset ℝ²) = {w, y, z, x} by
      rw [Finset.insert_comm x y, Finset.pair_comm x z]] at h5 ⊢
    exact exists_image_of hwx' h5 hwx
  by_cases hxy : dist x y = 1
  swap
  · rw [show ({w, x, y, z} : Finset ℝ²) = {x, w, z, y} by
      rw [Finset.insert_comm w x, Finset.pair_comm y z]] at h5 ⊢
    exact exists_image_of hxy' h5 hxy
  by_cases hxz : dist x z = 1
  swap
  · rw [show ({w, x, y, z} : Finset ℝ²) = {x, w, y, z} by rw [Finset.insert_comm w x]] at h5 ⊢
    exact exists_image_of hxz' h5 hxz
  by_cases hyz : dist y z = 1
  swap
  · rw [show ({w, x, y, z} : Finset ℝ²) = {y, w, x, z} by
      rw [Finset.insert_comm x y, Finset.insert_comm w y]] at h5 ⊢
    exact exists_image_of hyz' h5 hyz
  exact (not_four_unit hwx hwy hwz hxy hxz hyz).elim

open Finset in
/-- An isometric image of the rhombus has five unit pairs. -/
lemma unitDistNum_image (f : ℝ² ≃ᵢ ℝ²) :
    unitDistNum ({f a, f b, f c, f d} : Finset ℝ²) = 5 := by
  have hab : dist (f a) (f b) = 1 := by rw [f.dist_eq]; exact dist_ab
  have hac : dist (f a) (f c) = 1 := by rw [f.dist_eq]; exact dist_ac
  have hbc : dist (f b) (f c) = 1 := by rw [f.dist_eq]; exact dist_bc
  have hbd : dist (f b) (f d) = 1 := by rw [f.dist_eq]; exact dist_bd
  have hcd : dist (f c) (f d) = 1 := by rw [f.dist_eq]; exact dist_cd
  have had : dist (f a) (f d) ≠ 1 := by rw [f.dist_eq]; exact dist_ad_ne
  refine le_antisymm (unitDistNum_le_five_of _ _ _ _ had) ?_
  have hab' := ne_of_dist_one hab
  have hac' := ne_of_dist_one hac
  have hbc' := ne_of_dist_one hbc
  have hbd' := ne_of_dist_one hbd
  have hcd' := ne_of_dist_one hcd
  have had' : f a ≠ f d := fun h => a_ne_d (f.injective h)
  have hT : #({s(f a, f b), s(f a, f c), s(f b, f c), s(f b, f d), s(f c, f d)} :
      Finset (Sym2 ℝ²)) = 5 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] <;>
    simp [hab', hac', hbc', hbd', hcd', had', hab'.symm, hbc'.symm, hcd'.symm]
  rw [← hT]
  apply card_le_unitDistNum
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact ⟨f a, by simp, f b, by simp, hab, rfl⟩
  · exact ⟨f a, by simp, f c, by simp, hac, rfl⟩
  · exact ⟨f b, by simp, f c, by simp, hbc, rfl⟩
  · exact ⟨f b, by simp, f d, by simp, hbd, rfl⟩
  · exact ⟨f c, by simp, f d, by simp, hcd, rfl⟩

open Finset in
/-- FC's `erdos_668.variants.four_points`. -/
theorem four_points :
    ∃ a b c d : ℝ², dist a b = 1 ∧ dist a c = 1 ∧ dist b c = 1 ∧ dist b d = 1 ∧ dist c d = 1 ∧
      ({a, b, c, d} : Finset ℝ²).card = 4 ∧
      ∀ B : Finset ℝ², B.card = 4 →
        (unitDistNum B = maxUnitDistances 4 ↔ ∃ f : ℝ² ≃ᵢ ℝ², f '' {a, b, c, d} = B) := by
  refine ⟨a, b, c, d, dist_ab, dist_ac, dist_bc, dist_bd, dist_cd, card_abcd, fun B hB => ?_⟩
  rw [maxUnitDistances_four]
  refine ⟨fun h => exists_image hB h, ?_⟩
  rintro ⟨f, hf⟩
  rw [image_abcd] at hf
  rw [← Finset.coe_inj.1 hf]
  exact unitDistNum_image f

end

end ErdosSwarm.Erdos668

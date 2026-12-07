import ErdosSwarm.Erdos507Upper
import Mathlib.NumberTheory.Bertrand

/-!
# Erdős #507: Erdős's lower bound `α(n) ≫ 1/n²`

For a prime `p` and `x < p`, put `P x = (x, x² mod p) / (2p)`. These points lie in `[0, 1/2)²`,
inside the unit disk. For distinct `x, y, z < p`, twice the area of the triangle `P x, P y, P z`
times `4p²` is the integer `D = (x - z)(f y - f z) - (y - z)(f x - f z)` with `f t = t² mod p`,
and modulo `p` it is `(x - z)(y - z)(y - x) ≠ 0`. So `|D| ≥ 1` and every triangle has area at
least `1/(8p²)`. Taking `n` of these points with `n < p ≤ 2n` (Bertrand) gives
`α(n) ≥ 1/(32 n²)` for `n ≥ 8`.
-/

open Asymptotics Filter
open scoped EuclideanGeometry

open _root_.Erdos507

namespace ErdosSwarm.Erdos507

/-- The signed area by the shoelace formula. -/
lemma triangle_area_eq (a b c : ℝ²) : EuclideanGeometry.triangle_area a b c =
    ((a 0 - c 0) * (b 1 - c 1) - (b 0 - c 0) * (a 1 - c 1)) / 2 := by
  rw [EuclideanGeometry.triangle_area_eq_det, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons,
    Matrix.tail_cons, Matrix.head_fin_const]
  ring

/-- Three points of a collinear set span a triangle of area zero. -/
lemma triangle_area_eq_zero_of_collinear {s : Set ℝ²} (hs : Collinear ℝ s) {a b c : ℝ²}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) : EuclideanGeometry.triangle_area a b c = 0 := by
  obtain ⟨p₀, v, h⟩ := (collinear_iff_exists_forall_eq_smul_vadd s).1 hs
  obtain ⟨ra, rfl⟩ := h a ha
  obtain ⟨rb, rfl⟩ := h b hb
  obtain ⟨rc, rfl⟩ := h c hc
  rw [triangle_area_eq]
  simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The residue `x² mod p`. -/
def sqMod (p x : ℕ) : ℕ := x ^ 2 % p

/-- Erdős's point `(x, x² mod p) / (2p)`. -/
noncomputable def parabolaPt (p x : ℕ) : ℝ² :=
  !₂[(x : ℝ) / (2 * p), (sqMod p x : ℝ) / (2 * p)]

@[simp] lemma parabolaPt_zero (p x : ℕ) : parabolaPt p x 0 = (x : ℝ) / (2 * p) := rfl

@[simp] lemma parabolaPt_one (p x : ℕ) : parabolaPt p x 1 = (sqMod p x : ℝ) / (2 * p) := rfl

/-- The integer `D` behind the area of three parabola points. -/
def areaNum (p x y z : ℕ) : ℤ :=
  ((x : ℤ) - z) * ((sqMod p y : ℤ) - sqMod p z) - ((y : ℤ) - z) * ((sqMod p x : ℤ) - sqMod p z)

lemma triangle_area_parabolaPt {p : ℕ} (hp : 0 < p) (x y z : ℕ) :
    EuclideanGeometry.triangle_area (parabolaPt p x) (parabolaPt p y) (parabolaPt p z) =
      (areaNum p x y z : ℝ) / (8 * (p : ℝ) ^ 2) := by
  have hpr : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [triangle_area_eq]
  simp only [parabolaPt_zero, parabolaPt_one, areaNum]
  push_cast
  field_simp
  ring

/-- Modulo `p`, the area numerator is `(x - z)(y - z)(y - x)`; it is nonzero for distinct
`x, y, z < p`. -/
lemma areaNum_ne_zero {p : ℕ} (hp : p.Prime) {x y z : ℕ} (hx : x < p) (hy : y < p) (hz : z < p)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : areaNum p x y z ≠ 0 := by
  have := Fact.mk hp
  intro h0
  have hcast : ((areaNum p x y z : ℤ) : ZMod p) =
      ((x : ZMod p) - z) * ((y : ZMod p) - z) * ((y : ZMod p) - x) := by
    simp only [areaNum, sqMod]
    push_cast
    ring
  rw [h0, Int.cast_zero] at hcast
  have hne : ∀ {a b : ℕ}, a < p → b < p → a ≠ b → (a : ZMod p) - b ≠ 0 := by
    intro a b ha hb hab h
    rw [sub_eq_zero, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha,
      Nat.mod_eq_of_lt hb] at h
    exact hab h
  exact mul_ne_zero (mul_ne_zero (hne hx hz hxz) (hne hy hz hyz)) (hne hy hx hxy.symm)
    hcast.symm

/-- Every triangle of distinct parabola points has area at least `1/(8p²)`. -/
lemma le_abs_triangle_area_parabolaPt {p : ℕ} (hp : p.Prime) {x y z : ℕ} (hx : x < p)
    (hy : y < p) (hz : z < p) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    1 / (8 * (p : ℝ) ^ 2) ≤
      |EuclideanGeometry.triangle_area (parabolaPt p x) (parabolaPt p y) (parabolaPt p z)| := by
  have hp0 : (0 : ℝ) < 8 * (p : ℝ) ^ 2 := by
    have : (0 : ℝ) < p := by exact_mod_cast hp.pos
    positivity
  rw [triangle_area_parabolaPt hp.pos, abs_div, abs_of_pos hp0]
  apply div_le_div_of_nonneg_right _ hp0.le
  have h1 : (1 : ℤ) ≤ |areaNum p x y z| :=
    Int.one_le_abs (areaNum_ne_zero hp hx hy hz hxy hxz hyz)
  have h2 : ((1 : ℤ) : ℝ) ≤ ((|areaNum p x y z| : ℤ) : ℝ) := Int.cast_le.2 h1
  simpa [Int.cast_abs] using h2

/-- Parabola points with `x < p` lie in the unit disk. -/
lemma parabolaPt_mem_closedBall {p x : ℕ} (hp : 0 < p) (hx : x < p) :
    parabolaPt p x ∈ Metric.closedBall (0 : ℝ²) 1 := by
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  have hx' : (x : ℝ) < p := by exact_mod_cast hx
  have hf' : (sqMod p x : ℝ) < p := by exact_mod_cast Nat.mod_lt _ hp
  have h0 : (0 : ℝ) ≤ (x : ℝ) / (2 * p) := by positivity
  have h1 : (x : ℝ) / (2 * p) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have h2 : (0 : ℝ) ≤ (sqMod p x : ℝ) / (2 * p) := by positivity
  have h3 : (sqMod p x : ℝ) / (2 * p) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_one, Fin.sum_univ_two]
  simp only [parabolaPt_zero, parabolaPt_one, Real.norm_eq_abs, sq_abs]
  nlinarith

lemma parabolaPt_injective {p : ℕ} (hp : 0 < p) : Function.Injective (parabolaPt p) := by
  intro x y h
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  have := congrArg (fun q : ℝ² => q 0) h
  simp only [parabolaPt_zero] at this
  rw [div_left_inj' (by positivity)] at this
  exact_mod_cast this

/-- Erdős's set: the first `n` parabola points. -/
noncomputable def erdosSet (p n : ℕ) : Finset ℝ² := (Finset.range n).image (parabolaPt p)

lemma card_erdosSet {p : ℕ} (hp : 0 < p) (n : ℕ) : (erdosSet p n).card = n := by
  rw [erdosSet, Finset.card_image_of_injective _ (parabolaPt_injective hp), Finset.card_range]

lemma erdosSet_subset {p n : ℕ} (hp : 0 < p) (hn : n ≤ p) :
    (erdosSet p n : Set ℝ²) ⊆ Metric.closedBall (0 : ℝ²) 1 := by
  intro q hq
  rw [erdosSet, Finset.coe_image, Set.mem_image] at hq
  obtain ⟨x, hx, rfl⟩ := hq
  exact parabolaPt_mem_closedBall hp (lt_of_lt_of_le (Finset.mem_range.1 hx) hn)

lemma not_collinear_erdosSet {p n : ℕ} (hp : p.Prime) (h3 : 3 ≤ n) (hn : n ≤ p) :
    ¬ Collinear ℝ (erdosSet p n : Set ℝ²) := by
  intro hc
  have hm : ∀ x < n, parabolaPt p x ∈ (erdosSet p n : Set ℝ²) := fun x hx =>
    Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_range.2 hx))
  have h0 := triangle_area_eq_zero_of_collinear hc (hm 0 (by omega)) (hm 1 (by omega))
    (hm 2 (by omega))
  have hb := le_abs_triangle_area_parabolaPt hp (x := 0) (y := 1) (z := 2) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [h0, abs_zero] at hb
  have : (0 : ℝ) < 1 / (8 * (p : ℝ) ^ 2) := by
    have : (0 : ℝ) < p := by exact_mod_cast hp.pos
    positivity
  linarith

/-- Erdős's set of `n ≥ 3` points (with `n ≤ p`) has every triangle of area at least
`1/(8p²)`. -/
lemma le_minTriangleArea_erdosSet {p n : ℕ} (hp : p.Prime) (h3 : 3 ≤ n) (hn : n ≤ p) :
    1 / (8 * (p : ℝ) ^ 2) ≤ minTriangleArea (erdosSet p n) := by
  apply le_csInf
  · refine ⟨_, ![parabolaPt p 0, parabolaPt p 1, parabolaPt p 2], ?_, ?_, rfl⟩
    · have hi := parabolaPt_injective hp.pos
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [hi.eq_iff]
    · have hm : ∀ x < n, parabolaPt p x ∈ erdosSet p n := fun x hx =>
        Finset.mem_image_of_mem _ (Finset.mem_range.2 hx)
      intro i
      fin_cases i
      exacts [hm 0 (by omega), hm 1 (by omega), hm 2 (by omega)]
  · rintro r ⟨q, hq, hS, rfl⟩
    have hx : ∀ i, ∃ x < n, parabolaPt p x = q i := by
      intro i
      obtain ⟨x, hx, e⟩ := Finset.mem_image.1 (hS i)
      exact ⟨x, Finset.mem_range.1 hx, e⟩
    choose f hf hfq using hx
    have hfinj : ∀ i j, i ≠ j → f i ≠ f j := by
      intro i j hij hfe
      apply hij
      apply hq
      rw [← hfq i, ← hfq j, hfe]
    have e : q = fun i => parabolaPt p (f i) := funext fun i => (hfq i).symm
    rw [e]
    exact le_abs_triangle_area_parabolaPt hp (by have := hf 0; omega) (by have := hf 1; omega)
      (by have := hf 2; omega) (hfinj 0 1 (by decide)) (hfinj 0 2 (by decide))
      (hfinj 1 2 (by decide))

/-- For `n ≥ 8`, every admissible set has `minTriangleArea ≤ 4`, so the image is bounded. -/
lemma bddAbove_minTriangleArea {n : ℕ} (hn : 8 ≤ n) :
    BddAbove (minTriangleArea '' { S : Finset ℝ² |
      S.card = n ∧ ↑S ⊆ Metric.closedBall (0 : ℝ²) 1 ∧ ¬ Collinear ℝ (S : Set ℝ²) }) := by
  refine ⟨4, ?_⟩
  rintro x ⟨S, ⟨hcard, hS, -⟩, rfl⟩
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc, harea⟩ :=
    exists_small_triangle hS (m := 1) one_pos (by omega)
  refine (minTriangleArea_le ha hb hc hab hac hbc).trans ?_
  simpa using harea

/-- For `n ≥ 8`, `α n ≥ 1/(32 n²)`. -/
lemma le_α (n : ℕ) (hn : 8 ≤ n) : 1 / (32 * (n : ℝ) ^ 2) ≤ α n := by
  obtain ⟨p, hp, hnp, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  have hmem : erdosSet p n ∈ { S : Finset ℝ² |
      S.card = n ∧ ↑S ⊆ Metric.closedBall (0 : ℝ²) 1 ∧ ¬ Collinear ℝ (S : Set ℝ²) } :=
    ⟨card_erdosSet hp.pos n, erdosSet_subset hp.pos hnp.le,
      not_collinear_erdosSet hp (by omega) hnp.le⟩
  refine le_trans ?_ (le_csSup (bddAbove_minTriangleArea hn) ⟨_, hmem, rfl⟩)
  refine le_trans ?_ (le_minTriangleArea_erdosSet hp (by omega) hnp.le)
  have hnr : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp2r : (p : ℝ) ≤ 2 * n := by exact_mod_cast hp2
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith

/-- Erdős #507, Erdős's lower bound: `α(n) ≫ 1/n²`. -/
theorem lower_erdos : α ≫ (fun n ↦ 1 / (n : ℝ) ^ 2) := by
  refine IsBigO.of_bound 32 ?_
  filter_upwards [eventually_ge_atTop 8] with n hn
  have hnr : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h := le_α n hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (α_nonneg n),
    abs_of_pos (by positivity : (0 : ℝ) < 1 / (n : ℝ) ^ 2)]
  calc 1 / (n : ℝ) ^ 2 = 32 * (1 / (32 * (n : ℝ) ^ 2)) := by field_simp
    _ ≤ 32 * α n := by linarith

end ErdosSwarm.Erdos507

import FormalConjectures.ErdosProblems.«507»

/-!
# Erdős #507: the trivial upper bound `α(n) ≪ 1/n`

For `n` points in the unit disk, cut `[-1, 1]` into `m + 1` vertical strips of width `2/m` with
`2(m + 1) < n`. Some strip holds three of the points, and a triangle whose vertices lie in a
strip of width `w` and height `2` has area at most `2w`. With `m = (n - 3)/2` this gives
`α(n) ≤ 4/m ≤ 16/n` for `n ≥ 8`.
-/

open Asymptotics Filter
open scoped EuclideanGeometry

open _root_.Erdos507

namespace ErdosSwarm.Erdos507

/-- Coordinates of a point of the closed unit disk lie in `[-1, 1]`. -/
lemma abs_coord_le {p : ℝ²} (hp : p ∈ Metric.closedBall (0 : ℝ²) 1) (i : Fin 2) :
    |p i| ≤ 1 := by
  rw [mem_closedBall_zero_iff] at hp
  have := PiLp.norm_apply_le p i
  rw [Real.norm_eq_abs] at this
  exact this.trans hp

/-- A triangle whose vertices have `x`-coordinates within `w` of each other and
`y`-coordinates within `2` of each other has area at most `2w`. -/
lemma abs_triangle_area_le (a b c : ℝ²) {w : ℝ} (ha0 : |a 0 - c 0| ≤ w)
    (hb0 : |b 0 - c 0| ≤ w) (ha1 : |a 1 - c 1| ≤ 2) (hb1 : |b 1 - c 1| ≤ 2) :
    |EuclideanGeometry.triangle_area a b c| ≤ 2 * w := by
  have hw : 0 ≤ w := (abs_nonneg _).trans ha0
  have e : EuclideanGeometry.triangle_area a b c =
      ((a 0 - c 0) * (b 1 - c 1) - (b 0 - c 0) * (a 1 - c 1)) / 2 := by
    rw [EuclideanGeometry.triangle_area_eq_det, Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons,
      Matrix.tail_cons, Matrix.head_fin_const]
    ring
  rw [e, abs_div, abs_two]
  have h1 : |(a 0 - c 0) * (b 1 - c 1)| ≤ w * 2 := by
    rw [abs_mul]; exact mul_le_mul ha0 hb1 (abs_nonneg _) hw
  have h2 : |(b 0 - c 0) * (a 1 - c 1)| ≤ w * 2 := by
    rw [abs_mul]; exact mul_le_mul hb0 ha1 (abs_nonneg _) hw
  have h3 := abs_sub _ _ |>.trans (add_le_add h1 h2)
  linarith [abs_sub ((a 0 - c 0) * (b 1 - c 1)) ((b 0 - c 0) * (a 1 - c 1))]

/-- `minTriangleArea` is nonnegative. -/
lemma minTriangleArea_nonneg (S : Finset ℝ²) : 0 ≤ minTriangleArea S := by
  apply Real.sInf_nonneg
  rintro x ⟨p, -, -, rfl⟩
  exact abs_nonneg _

/-- Three distinct points of `S` bound `minTriangleArea S` by the area of their triangle. -/
lemma minTriangleArea_le {S : Finset ℝ²} {a b c : ℝ²} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    minTriangleArea S ≤ |EuclideanGeometry.triangle_area a b c| := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro x ⟨p, -, -, rfl⟩
    exact abs_nonneg _
  · refine ⟨![a, b, c], ?_, ?_, rfl⟩
    · intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
    · intro i
      fin_cases i <;> simpa

/-- The strip index of a point: `⌊(x + 1) m / 2⌋`. -/
noncomputable def strip (m : ℕ) (p : ℝ²) : ℕ := ⌊(p 0 + 1) * m / 2⌋₊

lemma strip_lt {m : ℕ} {p : ℝ²} (hp : p ∈ Metric.closedBall (0 : ℝ²) 1) :
    strip m p < m + 1 := by
  have h := abs_coord_le hp 0
  rw [abs_le] at h
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  unfold strip
  rw [Nat.floor_lt (div_nonneg (mul_nonneg (by linarith) hm) zero_le_two)]
  push_cast
  nlinarith

/-- Two points in the same strip have `x`-coordinates less than `2/m` apart. -/
lemma abs_sub_le_of_strip_eq {m : ℕ} (hm : 0 < m) {p q : ℝ²}
    (hp : p ∈ Metric.closedBall (0 : ℝ²) 1) (hq : q ∈ Metric.closedBall (0 : ℝ²) 1)
    (h : strip m p = strip m q) : |p 0 - q 0| ≤ 2 / m := by
  have hp0 := abs_coord_le hp 0
  have hq0 := abs_coord_le hq 0
  rw [abs_le] at hp0 hq0
  have hmr : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hp1 : (0 : ℝ) ≤ (p 0 + 1) * m / 2 :=
    div_nonneg (mul_nonneg (by linarith) hmr.le) zero_le_two
  have hq1 : (0 : ℝ) ≤ (q 0 + 1) * m / 2 :=
    div_nonneg (mul_nonneg (by linarith) hmr.le) zero_le_two
  have a1 := Nat.floor_le hp1
  have a2 := Nat.lt_floor_add_one ((p 0 + 1) * m / 2)
  have b1 := Nat.floor_le hq1
  have b2 := Nat.lt_floor_add_one ((q 0 + 1) * m / 2)
  unfold strip at h
  rw [h] at a1 a2
  have k1 : (p 0 - q 0) * m ≤ 2 := by linarith
  have k2 : (q 0 - p 0) * m ≤ 2 := by linarith
  rw [abs_le]
  constructor
  · have : q 0 - p 0 ≤ 2 / m := by rw [le_div_iff₀ hmr]; exact k2
    linarith
  · rw [le_div_iff₀ hmr]; exact k1

/-- Among more than `2(m + 1)` points of the unit disk, three span a triangle of area at most
`4/m`. -/
lemma exists_small_triangle {S : Finset ℝ²} (hS : (S : Set ℝ²) ⊆ Metric.closedBall 0 1)
    {m : ℕ} (hm : 0 < m) (hn : 2 * (m + 1) < S.card) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      |EuclideanGeometry.triangle_area a b c| ≤ 4 / m := by
  have hmaps : ∀ p ∈ S, strip m p ∈ Finset.range (m + 1) := fun p hp =>
    Finset.mem_range.2 (strip_lt (hS hp))
  obtain ⟨k, -, hk⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to (n := 2) hmaps
    (by rw [Finset.card_range]; linarith)
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.1 hk
  rw [Finset.mem_filter] at ha hb hc
  refine ⟨a, ha.1, b, hb.1, c, hc.1, hab, hac, hbc, ?_⟩
  have hA := hS ha.1
  have hB := hS hb.1
  have hC := hS hc.1
  have e : (4 : ℝ) / m = 2 * (2 / m) := by ring
  rw [e]
  apply abs_triangle_area_le
  · exact abs_sub_le_of_strip_eq hm hA hC (ha.2.trans hc.2.symm)
  · exact abs_sub_le_of_strip_eq hm hB hC (hb.2.trans hc.2.symm)
  · have := abs_coord_le hA 1; have := abs_coord_le hC 1
    rw [abs_le] at *; constructor <;> linarith
  · have := abs_coord_le hB 1; have := abs_coord_le hC 1
    rw [abs_le] at *; constructor <;> linarith

/-- `α n` is nonnegative. -/
lemma α_nonneg (n : ℕ) : 0 ≤ α n := by
  apply Real.sSup_nonneg
  rintro x ⟨S, -, rfl⟩
  exact minTriangleArea_nonneg S

/-- For `n ≥ 8`, `α n ≤ 16/n`. -/
lemma α_le (n : ℕ) (hn : 8 ≤ n) : α n ≤ 16 / n := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  apply Real.sSup_le _ (by positivity)
  rintro x ⟨S, ⟨hcard, hS, -⟩, rfl⟩
  set m := (n - 3) / 2 with hm_def
  have hm : 0 < m := by omega
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc, harea⟩ :=
    exists_small_triangle hS hm (by omega)
  refine (minTriangleArea_le ha hb hc hab hac hbc).trans (harea.trans ?_)
  have hmr : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have h4 : (n : ℝ) ≤ 4 * m := by exact_mod_cast (by omega : n ≤ 4 * m)
  rw [div_le_div_iff₀ hmr hnr]
  linarith

/-- Erdős #507, the trivial upper bound: `α(n) ≪ 1/n`. -/
theorem upper_trivial : α ≪ (fun n ↦ 1 / (n : ℝ)) := by
  refine IsBigO.of_bound 16 ?_
  filter_upwards [eventually_ge_atTop 8] with n hn
  have hnr : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (α_nonneg n),
    abs_of_pos (by positivity : (0 : ℝ) < 1 / n)]
  calc α n ≤ 16 / n := α_le n hn
    _ = 16 * (1 / n) := by ring

end ErdosSwarm.Erdos507

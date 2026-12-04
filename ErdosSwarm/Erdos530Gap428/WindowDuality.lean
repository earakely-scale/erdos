import ErdosSwarm.Erdos530Gap428.Data
import ErdosSwarm.Erdos530Gap.WindowEnergy

/-!
# Tent duality for the 1/135 row of Erdős #530

Equation (5) of `experiments/erdos530/upper-smaller-k/NOTES.md` without the
local-score term. Each tent of the kernel `W` is the overlap of two boxes of its
width, so `W` is positive semidefinite: for real weights `c` at real locations `x`,
`∑ c i * c j * W (x i - x j)` is a nonnegative combination of integrals of squares
of weighted box sums. Coincident locations and negative weights are allowed.
`tent_dual` applies this to the seed, with weight `1 / b` at each `y k`, minus the
signed grid measure.
-/

namespace ErdosSwarm.Erdos530Gap428

open Finset MeasureTheory ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Gap.WindowAnalysis

noncomputable section

private lemma box_mul (h a b : ℝ) :
    (fun t => box h a t * box h b t) =
      (Set.Ioc (max (a - h) (b - h)) (min a b)).indicator (fun _ => 1) := by
  rw [← Set.Ioc_inter_Ioc]
  funext t
  by_cases ha : t ∈ Set.Ioc (a - h) a <;> by_cases hb : t ∈ Set.Ioc (b - h) b <;>
    simp [box, ha, hb]

private lemma integrable_box_mul (h a b : ℝ) : Integrable (fun t => box h a t * box h b t) := by
  rw [box_mul]
  exact (integrableOn_const (by simp [Real.volume_Ioc])).integrable_indicator measurableSet_Ioc

/-- Two boxes of width `h` overlap in length `(h - |a - b|)₊`, in either order
and also when `a = b`. -/
private lemma integral_box_mul (h a b : ℝ) :
    (∫ t, box h a t * box h b t) = max (h - |a - b|) 0 := by
  rw [box_mul, integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc,
    smul_eq_mul, mul_one]
  congr 1
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab, max_eq_right (by linarith), abs_of_nonpos (by linarith)]
    ring
  · rw [min_eq_right hab, max_eq_left (by linarith), abs_of_nonneg (by linarith)]
    ring

/-- The tent of half-width `h` is a positive semidefinite kernel on the line. -/
theorem tent_posSemidef {ι : Type*} (s : Finset ι) (c x : ι → ℝ) {h : ℝ} (hh : 0 < h) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * max (1 - |x i - x j| / h) 0 := by
  have hsq : ∀ t, (∑ i ∈ s, c i * box h (x i) t) ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s, c i * c j * (box h (x i) t * box h (x j) t) := by
    intro t
    rw [sq, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have hint : (∫ t, (∑ i ∈ s, c i * box h (x i) t) ^ 2) =
      ∑ i ∈ s, ∑ j ∈ s, c i * c j * max (h - |x i - x j|) 0 := by
    simp only [hsq]
    rw [integral_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => (integrable_box_mul h _ _).const_mul _]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (integrable_box_mul h _ _).const_mul _]
    refine sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, integral_box_mul]
  have hnn : 0 ≤ ∫ t, (∑ i ∈ s, c i * box h (x i) t) ^ 2 :=
    integral_nonneg fun t => sq_nonneg _
  have hdiv : ∑ i ∈ s, ∑ j ∈ s, c i * c j * max (1 - |x i - x j| / h) 0 =
      (∑ i ∈ s, ∑ j ∈ s, c i * c j * max (h - |x i - x j|) 0) / h := by
    rw [sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_div]
    refine sum_congr rfl fun j _ => ?_
    have hmax : max (1 - |x i - x j| / h) 0 = max (h - |x i - x j|) 0 / h := by
      rw [← max_div_div_right hh.le, zero_div, sub_div, div_self hh.ne']
    rw [hmax, mul_div_assoc]
  rw [hdiv, ← hint]
  exact div_nonneg hnn hh.le

private lemma list_posSemidef {ι : Type*} (s : Finset ι) (c x : ι → ℝ) (forward : Bool) :
    ∀ L : List (ℕ × ℚ × ℚ), (∀ w ∈ L, 0 < w.1 ∧ 0 ≤ w.2.1 ∧ 0 ≤ w.2.2) →
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j *
        (L.map fun (d, p, n) =>
          ((if forward then p else n : ℚ) : ℝ) * max (1 - 28 * |x i - x j| / d) 0).sum
  | [], _ => by simp
  | (d, p, n) :: L, hL => by
    have ih := list_posSemidef s c x forward L fun w hw => hL w (List.mem_cons_of_mem _ hw)
    obtain ⟨hd, hp, hn⟩ := hL (d, p, n) List.mem_cons_self
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have hq : (0 : ℝ) ≤ ((if forward then p else n : ℚ) : ℝ) := by
      cases forward <;> simpa using by assumption
    have hT := tent_posSemidef s c x (h := (d : ℝ) / 28) (by positivity)
    simp only [List.map_cons, List.sum_cons, mul_add, sum_add_distrib]
    refine add_nonneg ?_ ih
    have hrw : ∑ i ∈ s, ∑ j ∈ s, c i * c j *
          (((if forward then p else n : ℚ) : ℝ) * max (1 - 28 * |x i - x j| / d) 0) =
        ((if forward then p else n : ℚ) : ℝ) *
          ∑ i ∈ s, ∑ j ∈ s, c i * c j * max (1 - |x i - x j| / ((d : ℝ) / 28)) 0 := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      have : 28 * |x i - x j| / d = |x i - x j| / ((d : ℝ) / 28) := by field_simp
      rw [this]
      ring
    rw [hrw]
    exact mul_nonneg hq hT

private lemma windows_nonneg : ∀ w ∈ windows, 0 < w.1 ∧ 0 ≤ w.2.1 ∧ 0 ≤ w.2.2 := by
  intro w hw
  simp only [windows, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- The kernel of the 1/135 row is positive semidefinite on the real line. -/
theorem W_posSemidef {ι : Type*} (s : Finset ι) (c x : ι → ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * W (x i - x j) := by
  have ht := list_posSemidef s c x true windows windows_nonneg
  have hf := list_posSemidef s c x false windows windows_nonneg
  have : ∑ i ∈ s, ∑ j ∈ s, c i * c j * W (x i - x j) =
      ∑ i ∈ s, ∑ j ∈ s, c i * c j * weight true (x i - x j) +
        ∑ i ∈ s, ∑ j ∈ s, c i * c j * weight false (x i - x j) := by
    simp only [W, mul_add, sum_add_distrib]
  rw [this]
  exact add_nonneg ht hf

theorem W_sub_comm (u v : ℝ) : W (u - v) = W (v - u) := by
  unfold W weight
  rw [abs_sub_comm]

theorem W_cast (q : ℚ) : ((W q : ℚ) : ℝ) = W (q : ℝ) := by
  simp only [W, weight, windows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  rfl

/-- 4. Tent duality: twice the pairing of the seed with a signed grid measure,
minus the grid energy, is at most the energy of the seed. -/
theorem tent_dual (S : Finset ℕ) (y : ℕ → ℝ) {b : ℝ} (hb : 0 < b) (a : Node → ℤ) :
    2 * (∑ k ∈ S, potential a (y k)) / b - (gridEnergy a : ℝ) ≤
      seedEnergy S y b := by
  have hpsd := W_posSemidef (S.disjSum (univ : Finset Node))
    (Sum.elim (fun _ => 1 / b) fun k => -(charge a k : ℝ))
    (Sum.elim y fun k => (node k : ℝ))
  simp only [sum_disjSum, Sum.elim_inl, Sum.elim_inr, sum_add_distrib] at hpsd
  have hA : ∑ i ∈ S, ∑ k ∈ S, 1 / b * (1 / b) * W (y i - y k) = seedEnergy S y b := by
    rw [seedEnergy, sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_div]
    refine sum_congr rfl fun k _ => ?_
    field_simp
  have hB : ∑ i ∈ S, ∑ k : Node, 1 / b * -(charge a k : ℝ) * W (y i - (node k : ℝ)) =
      -((∑ k ∈ S, potential a (y k)) / b) := by
    rw [sum_div, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [potential, sum_div, ← sum_neg_distrib]
    refine sum_congr rfl fun k _ => ?_
    ring
  have hC : ∑ j : Node, ∑ k ∈ S, -(charge a j : ℝ) * (1 / b) * W ((node j : ℝ) - y k) =
      -((∑ k ∈ S, potential a (y k)) / b) := by
    rw [sum_comm, ← hB]
    refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
    rw [W_sub_comm]
    ring
  have hD : ∑ j : Node, ∑ k : Node,
        -(charge a j : ℝ) * -(charge a k : ℝ) * W ((node j : ℝ) - (node k : ℝ)) =
      (gridEnergy a : ℝ) := by
    simp only [gridEnergy, gridPotential, Rat.cast_sum, Rat.cast_mul, W_cast, Rat.cast_sub,
      mul_sum]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    ring
  rw [hA, hB, hC, hD] at hpsd
  rw [mul_div_assoc]
  linarith

end

end ErdosSwarm.Erdos530Gap428

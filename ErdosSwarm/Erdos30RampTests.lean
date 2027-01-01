import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
# A common perturbation for two consecutive renewal widths

Average a cutoff at H against both discrete ramps. Averaging in either
order gives the same function. Summing differences against the first
ramp solves the renewal equation, leaving the other ramp's mean in
the affine part of the solution. The two intercepts differ by 1/3.

This finite test is for the smoothing certificates considered in
`experiments/erdos30/b2_kernels/NOTES.md`.
-/

namespace ErdosSwarm.Erdos30

open Finset

noncomputable section

namespace RampTests

private def count (n : ℕ) : ℝ := n * ((n : ℝ)+1)/2

/-- Average f(t+j) over 0 ≤ j ≤ i < n. -/
private def avg (n : ℕ) (f : ℕ → ℝ) (t : ℕ) : ℝ :=
  (∑ i ∈ range n, ∑ j ∈ range (i+1), f (t+j)) / count n

private theorem count_pos {n : ℕ} (hn : 0 < n) : 0 < count n := by
  unfold count
  positivity

private theorem count_eq (n : ℕ) : ∑ i ∈ range n, ((i : ℝ)+1) = count n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [sum_range_succ, ih]
    unfold count
    push_cast
    ring

private theorem moment (n : ℕ) :
    (∑ i ∈ range n, ∑ j ∈ range (i+1), (j : ℝ)) = count n * (n-1)/3 := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ' (fun j => (j : ℝ)), ih]
    push_cast
    rw [count_eq]
    unfold count
    push_cast
    ring

private theorem commute (n k : ℕ) (f : ℕ → ℝ) :
    avg n (avg k f) = avg k (avg n f) := by
  funext t
  have ha (r : ℕ) (g : ℕ → ℝ) (j : ℕ) :
      avg r g j = (∑ x ∈ (range r).sigma (fun a => range (a+1)), g (j+x.2)) / count r := by
    rw [avg, sum_sigma']
  simp only [ha, ← sum_div, div_div]
  rw [mul_comm (count k)]
  rw [sum_comm]
  simp only [Nat.add_right_comm t]

private def cut (H j : ℕ) : ℝ := if j < H then 1 else 0

private def tail (H j : ℕ) : ℝ := ((H-j : ℕ) : ℝ)

private theorem support {H : ℕ} {f : ℕ → ℝ} (h : ∀ i ≥ H, f i = 0) (n : ℕ) :
    ∀ i ≥ H, avg n f i = 0 := by
  intro i hi
  simp [avg, show ∀ j, f (i+j) = 0 from fun j => h _ (by omega)]

private theorem bounded {n : ℕ} (hn : 0 < n) {f : ℕ → ℝ} (hf : ∀ i, f i ∈ Set.Icc 0 1)
    (i : ℕ) : avg n f i ∈ Set.Icc 0 1 := by
  unfold avg
  refine ⟨div_nonneg (sum_nonneg fun j _ => sum_nonneg fun k _ => (hf _).1)
    (count_pos hn).le, (div_le_one (count_pos hn)).2 ?_⟩
  rw [← count_eq]
  refine sum_le_sum fun j _ => ?_
  calc
    _ ≤ ∑ _ ∈ range (j+1), (1 : ℝ) := sum_le_sum fun k _ => (hf _).2
    _ = _ := by simp

private theorem affine {n m H : ℕ} (hn : 0 < n) (hH : m+n ≤ H+1)
    (i : ℕ) (hi : i < m) :
    avg n (tail H) i = (H : ℝ) - (n-1)/3 - i := by
  have he (j : ℕ) (hj : j ∈ range n) :
      (∑ k ∈ range (j+1), tail H (i+k)) =
      ((j : ℝ)+1)*(H-i) - ∑ k ∈ range (j+1), (k : ℝ) := by
    calc
      _ = ∑ k ∈ range (j+1), ((H : ℝ)-i-k) := by
        refine sum_congr rfl fun k hk => ?_
        have := mem_range.mp hj
        have := mem_range.mp hk
        rw [tail, Nat.cast_sub (by omega), Nat.cast_add]
        ring
      _ = _ := by rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_range]; push_cast; ring
  unfold avg
  rw [sum_congr rfl he, sum_sub_distrib, ← sum_mul, count_eq, moment,
    div_eq_iff (count_pos hn).ne']
  ring

private theorem difference (n H i : ℕ) :
    avg n (cut H) i = avg n (tail H) i - avg n (tail H) (i+1) := by
  have he (j : ℕ) : cut H (i+j) = tail H (i+j) - tail H (i+1+j) := by
    unfold cut tail
    split
    · rw [show H-(i+j) = H-(i+1+j)+1 by omega, Nat.cast_add, Nat.cast_one]
      ring
    · simp [show H-(i+j) = 0 by omega, show H-(i+1+j) = 0 by omega]
  simp only [avg, he, sum_sub_distrib, sub_div]

private theorem equation {n : ℕ} (hn : 0 < n) (k H i : ℕ) :
    let g := avg k (tail H)
    2*g i = ((n : ℝ)+1)*avg n (avg k (cut H)) i +
      (∑ j ∈ range n, 2*g (i+1+j))/n := by
  intro g
  have he (j : ℕ) : ∑ l ∈ range (j+1), avg k (cut H) (i+l) =
      g i - g (i+1+j) := by
    induction j with
    | zero => simpa [g] using difference k H i
    | succ j ih =>
      rw [sum_range_succ, ih, difference, show i+1+j = i+(j+1) by omega,
        show i+1+(j+1) = i+(j+1)+1 by omega]
      unfold g
      ring
  rw [avg, sum_congr rfl (fun j _ => he j), sum_sub_distrib, sum_const, card_range,
    nsmul_eq_mul, ← mul_sum]
  unfold count
  field_simp
  ring

end RampTests

open RampTests in
/-- A test supported below m+n for the renewal equations at n and n+1.
Its two responses have different intercepts on the first m indices. -/
theorem exists_ramp_tests (m n : ℕ) (hn : 0 < n) :
    let H := m+n
    ∃ f g h : ℕ → ℝ, (∀ i ≥ H, f i = 0) ∧ (∑ i ∈ range H, f i ^ 2 ≤ H) ∧
      (∀ i ≥ H, g i = 0) ∧ (∀ i ≥ H, h i = 0) ∧
      (∀ i < m, g i = (H : ℝ) - n/3 - i) ∧
      (∀ i < m, h i = (H : ℝ) - (n-1)/3 - i) ∧
      (∀ i, 2*g i = ((n : ℝ)+1)*f i + (∑ j ∈ range n, 2*g (i+1+j))/n) ∧
      (∀ i, 2*h i = ((↑(n+1 : ℕ) : ℝ)+1)*f i +
        (∑ j ∈ range (n+1), 2*h (i+1+j))/(↑(n+1 : ℕ) : ℝ)) := by
  intro H
  have hc (i : ℕ) (hi : H ≤ i) : cut H i = 0 := if_neg (not_lt.mpr hi)
  have ht (i : ℕ) (hi : H ≤ i) : tail H i = 0 := by simp [tail, Nat.sub_eq_zero_of_le hi]
  refine ⟨avg n (avg (n+1) (cut H)), avg (n+1) (tail H), avg n (tail H),
    support (support hc _) _, ?_, support ht _, support ht _, ?_,
    affine hn (by unfold H; omega), equation hn _ _, ?_⟩
  · have hcut (i) : cut H i ∈ Set.Icc 0 1 := by unfold cut; split <;> simp
    have hb := bounded hn (bounded (Nat.succ_pos n) hcut)
    refine (sum_le_sum (s := range H) (g := fun _ => (1 : ℝ)) fun i _ =>
      pow_le_one₀ (hb i).1 (hb i).2).trans ?_
    simp
  · intro i hi
    rw [affine (Nat.succ_pos n) (show m+(n+1) ≤ H+1 by unfold H; omega) i hi]
    push_cast
    ring
  · rw [commute n (n+1)]
    exact equation (Nat.succ_pos n) _ _

end

end ErdosSwarm.Erdos30

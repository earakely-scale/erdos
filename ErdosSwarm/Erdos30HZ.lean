import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
# Boundary weights for the Hou–Zhao smoothing argument

We formalize the kernel and boundary table in the single-kernel case of
Jianfeng Hou and Hongbin Zhao, *An Improved Upper Bound for Finite Sidon Sets via
Vector-Valued Smoothing*, arXiv:2607.01169, Theorem 2.1.
-/

open scoped BigOperators
open Finset

namespace ErdosSwarm.Erdos30
variable {B L N h m n r s t x : ℕ} {p w : ℕ → ℝ}

/-- Each of the first `m` blocks has width `h` and total mass `p i`. -/
noncomputable def stepKernel (m h : ℕ) (p : ℕ → ℝ) (s : ℕ) : ℝ :=
  if s < m * h then p (s / h) / h else 0

/-- Extend the supplied boundary weights by one beyond the first `B` blocks. -/
noncomputable def boundaryWeight (B : ℕ) (w : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j < B then w j else 1

/-- The table on the interval of length `N + m * h - 1`, where `B = L * m`. -/
noncomputable def table (N m h B : ℕ) (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n < B * h then w (n / h)
  else if N + m * h - 2 - n < B * h then w ((N + m * h - 2 - n) / h)
  else 1

private theorem sum_blocks (f : ℕ → ℝ) (m h : ℕ) :
    ∑ s ∈ range (m * h), f s = ∑ i ∈ range m, ∑ r ∈ range h, f (i * h + r) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

private theorem block_div (hpos : 0 < h) (hr : r < h) (i : ℕ) :
    (i * h + r) / h = i := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hr, zero_add]

private theorem block_lt {i m r h : ℕ} (hi : i < m) (hr : r < h) : i * h + r < m * h := by
  calc
    i * h + r < (i + 1) * h := by rw [Nat.add_mul, one_mul]; omega
    _ ≤ m * h := Nat.mul_le_mul_right h (by omega)

/-- Hou–Zhao's step kernel is nonnegative when its block masses are nonnegative. -/
theorem stepKernel_nonneg (hp : ∀ i < m, 0 ≤ p i) (s : ℕ) :
    0 ≤ stepKernel m h p s := by
  unfold stepKernel
  split
  · rename_i hs
    have hh : 0 < h := by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at hs
    exact div_nonneg (hp _ ((Nat.div_lt_iff_lt_mul hh).2 hs)) (Nat.cast_nonneg _)
  · exact le_rfl

/-- Hou–Zhao's step kernel preserves the total mass of the vector. -/
theorem sum_stepKernel (hpos : 0 < h) (m : ℕ) (p : ℕ → ℝ) :
    ∑ s ∈ range (m * h), stepKernel m h p s = ∑ i ∈ range m, p i := by
  rw [sum_blocks]
  apply sum_congr rfl
  intro i hi
  have hR : (h : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  calc
    ∑ r ∈ range h, stepKernel m h p (i * h + r) =
        ∑ _r ∈ range h, p i / (h : ℝ) := by
      apply sum_congr rfl
      intro r hr
      simp [stepKernel, block_lt (mem_range.mp hi) (mem_range.mp hr),
        block_div hpos (mem_range.mp hr)]
    _ = p i := by simp [sum_const, nsmul_eq_mul, div_eq_mul_inv, mul_left_comm, hR]

/-- Hou–Zhao's squared kernel norm is the squared vector norm divided by the block width. -/
theorem sum_stepKernel_sq (hpos : 0 < h) (m : ℕ) (p : ℕ → ℝ) :
    ∑ s ∈ range (m * h), stepKernel m h p s ^ 2 =
      (∑ i ∈ range m, p i ^ 2) / h := by
  rw [sum_blocks, sum_div]
  apply sum_congr rfl
  intro i hi
  have hR : (h : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  calc
    ∑ r ∈ range h, stepKernel m h p (i * h + r) ^ 2 =
        ∑ _r ∈ range h, (p i / (h : ℝ)) ^ 2 := by
      apply sum_congr rfl
      intro r hr
      simp [stepKernel, block_lt (mem_range.mp hi) (mem_range.mp hr),
        block_div hpos (mem_range.mp hr)]
    _ = p i ^ 2 / h := by
      simp only [sum_const, card_range, nsmul_eq_mul]
      field_simp

/-- The squared kernel norm in the form used by Hou–Zhao's master inequality. -/
theorem sum_stepKernel_sq_normalized (hpos : 0 < h) (hm : 0 < m) (p : ℕ → ℝ) :
    ∑ s ∈ range (m * h), stepKernel m h p s ^ 2 =
      ((m : ℝ) * ∑ i ∈ range m, p i ^ 2) / ((m : ℝ) * h) := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hhR : (h : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  rw [sum_stepKernel_sq hpos]
  field_simp

/-- Reflection of a symmetric Hou–Zhao step kernel reverses both block and within-block indices. -/
theorem stepKernel_reflect (hpos : 0 < h)
    (hp : ∀ i < m, p (m - 1 - i) = p i) (hs : s < m * h) :
    stepKernel m h p (m * h - 1 - s) = stepKernel m h p s := by
  have hi : s / h < m := (Nat.div_lt_iff_lt_mul hpos).2 hs
  have hr := Nat.mod_lt s hpos
  have hdec := Nat.mod_add_div s h
  have hm : m = (m - 1 - s / h) + s / h + 1 := by omega
  have hmul := congrArg (fun a : ℕ => a * h) hm
  simp only [Nat.add_mul, one_mul] at hmul
  have href : m * h - 1 - s = (m - 1 - s / h) * h + (h - 1 - s % h) := by
    rw [Nat.mul_comm h (s / h)] at hdec
    omega
  have hsr : m * h - 1 - s < m * h := by omega
  simp only [stepKernel, if_pos hs, if_pos hsr]
  rw [href, block_div hpos (show h - 1 - s % h < h by omega), hp _ hi]

/-- Reflection leaves the two-ended Hou–Zhao boundary table unchanged on its interval. -/
theorem table_reflect (hn : n < N + m * h - 1) (hN : 2 * (B * h) ≤ N)
    (hmh : 0 < m * h) :
    table N m h B w (N + m * h - 2 - n) = table N m h B w n := by
  have hrr : N + m * h - 2 - (N + m * h - 2 - n) = n := by omega
  unfold table
  rw [hrr]
  split_ifs <;> first | rfl | omega

private theorem table_eq_boundaryWeight (hpos : 0 < h) (hn : B * h ≤ N + m * h - 2 - n) :
    table N m h B w n = boundaryWeight B w (n / h) := by
  simp [table, boundaryWeight, not_lt.mpr hn, Nat.div_lt_iff_lt_mul hpos]

private theorem block_boundary_sum (f : ℕ → ℝ) (hpos : 0 < h) (ht : t < h) (q : ℕ) :
    ∑ r ∈ range h, f ((q * h + t + r) / h) =
      (h - t : ℕ) • f q + t • f (q + 1) := by
  have hsplit := sum_range_add (fun r => f ((q * h + t + r) / h)) (h - t) t
  rw [Nat.sub_add_cancel ht.le] at hsplit
  rw [hsplit]
  congr 1
  · rw [← card_range (h - t), ← sum_const]
    rw [card_range]
    apply sum_congr rfl
    intro r hr
    rw [show q * h + t + r = q * h + (t + r) by omega,
      block_div hpos (show t + r < h by simpa [mem_range, Nat.lt_sub_iff_add_lt,
        Nat.add_comm] using hr)]
  · rw [← card_range t, ← sum_const]
    rw [card_range]
    apply sum_congr rfl
    intro r hr
    have hr' := mem_range.mp hr
    rw [show q * h + t + (h - t + r) = (q + 1) * h + r by
      rw [Nat.add_mul, one_mul]; omega, block_div hpos (by omega)]

private theorem cover_left (hpos : 0 < h) (hx : x + B * h < N)
    (hp : ∑ i ∈ range m, p i = 1)
    (hcov : ∀ q ≤ B, 1 ≤ ∑ i ∈ range m, p i * boundaryWeight B w (q + i)) :
    1 ≤ ∑ s ∈ range (m * h), stepKernel m h p s * table N m h B w (x + s) := by
  have cover (q : ℕ) : 1 ≤ ∑ i ∈ range m, p i * boundaryWeight B w (q + i) := by
    by_cases hq : q ≤ B
    · exact hcov q hq
    · have heq : ∑ i ∈ range m, p i * boundaryWeight B w (q + i) = 1 := by
        rw [← hp]
        apply sum_congr rfl
        intro i _
        simp [boundaryWeight, show ¬q + i < B by omega]
      rw [heq]
  let t := x % h
  let q := x / h
  have ht : t < h := Nat.mod_lt _ hpos
  have hdec : x = q * h + t := by
    dsimp [q, t]
    rw [Nat.mul_comm, Nat.div_add_mod]
  have hR : (0 : ℝ) < h := by exact_mod_cast hpos
  have hcast : ((h - t : ℕ) : ℝ) + t = h := by
    exact_mod_cast (Nat.sub_add_cancel ht.le)
  have hblock (i : ℕ) (hi : i ∈ range m) :
      ∑ r ∈ range h, stepKernel m h p (i * h + r) * table N m h B w (x + (i * h + r)) =
        ((h - t : ℕ) : ℝ) / h * (p i * boundaryWeight B w (q + i)) +
        (t : ℝ) / h * (p i * boundaryWeight B w (q + 1 + i)) := by
    calc
      _ = ∑ r ∈ range h, (p i / (h : ℝ)) *
          boundaryWeight B w (((q + i) * h + t + r) / h) := by
        apply sum_congr rfl
        intro r hr
        have hs := block_lt (mem_range.mp hi) (mem_range.mp hr)
        rw [stepKernel, if_pos hs, block_div hpos (mem_range.mp hr),
          table_eq_boundaryWeight hpos (by omega)]
        congr 3
        rw [hdec, Nat.add_mul]
        omega
      _ = _ := by
        rw [← mul_sum, block_boundary_sum _ hpos ht, Nat.add_right_comm q i 1]
        simp only [nsmul_eq_mul]
        ring
  rw [sum_blocks, sum_congr rfl hblock, sum_add_distrib, ← mul_sum, ← mul_sum]
  calc
    1 = ((h - t : ℕ) : ℝ) / h * 1 + (t : ℝ) / h * 1 := by
      rw [mul_one, mul_one, ← add_div, hcast, div_self hR.ne']
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left (cover q) (by positivity))
      (mul_le_mul_of_nonneg_left (cover (q + 1)) (by positivity))

/-- The covering inequalities on block indices give Hou–Zhao's covering at every
point of the original interval. A translate between block boundaries interpolates
between two consecutive block inequalities. -/
theorem table_cover (hpos : 0 < h) (hN : 2 * (B * h) ≤ N) (hx : x < N)
    (hp : ∑ i ∈ range m, p i = 1)
    (hsymm : ∀ i < m, p (m - 1 - i) = p i)
    (hcov : ∀ q ≤ B, 1 ≤ ∑ i ∈ range m, p i * boundaryWeight B w (q + i)) :
    1 ≤ ∑ s ∈ range (m * h), stepKernel m h p s * table N m h B w (x + s) := by
  by_cases hleft : x + B * h < N
  · exact cover_left hpos hleft hp hcov
  · have href : N - 1 - x + B * h < N := by omega
    have heq :
        ∑ s ∈ range (m * h), stepKernel m h p s * table N m h B w (x + s) =
        ∑ s ∈ range (m * h), stepKernel m h p s * table N m h B w (N - 1 - x + s) := by
      rw [← sum_range_reflect (fun s => stepKernel m h p s * table N m h B w (x + s))]
      apply sum_congr rfl
      intro s hs
      have hs' := mem_range.mp hs
      rw [stepKernel_reflect hpos hsymm hs']
      have hindex : x + (m * h - 1 - s) = N + m * h - 2 - (N - 1 - x + s) := by omega
      rw [hindex, table_reflect (by omega) hN (by omega)]
    rw [heq]
    exact cover_left hpos href hp hcov

/-- The squared norm of Hou–Zhao's table is the interval length plus one correction
from each boundary. Each boundary weight occurs `h` times. -/
theorem sum_table_sq (hpos : 0 < h) (hm : 0 < m) (hN : 2 * (B * h) ≤ N) :
    ∑ n ∈ range (N + m * h - 1), table N m h B w n ^ 2 =
      (↑(N + m * h - 1) : ℝ) + 2 * (h : ℝ) * ∑ j ∈ range B, (w j ^ 2 - 1) := by
  let len := N + m * h - 1
  let correction (n : ℕ) : ℝ := if n < B * h then w (n / h) ^ 2 - 1 else 0
  change ∑ n ∈ range len, table N m h B w n ^ 2 =
    (len : ℝ) + 2 * (h : ℝ) * ∑ j ∈ range B, (w j ^ 2 - 1)
  have hlen : B * h ≤ len := by
    have := Nat.mul_pos hm hpos
    dsimp [len]
    omega
  have hsplit (n : ℕ) (hn : n ∈ range len) :
      table N m h B w n ^ 2 = 1 + correction n + correction (len - 1 - n) := by
    have hn' := mem_range.mp hn
    have hIndex : len - 1 - n = N + m * h - 2 - n := by dsimp [len]; omega
    rw [hIndex]
    have hpos' := Nat.mul_pos hm hpos
    simp only [table, correction]
    split_ifs <;> first | (dsimp [len] at hn'; omega) | ring
  have hcorrection : ∑ n ∈ range len, correction n =
      (h : ℝ) * ∑ j ∈ range B, (w j ^ 2 - 1) := by
    conv_lhs => rw [show len = B * h + (len - B * h) by omega, sum_range_add]
    have hzero : ∑ n ∈ range (len - B * h), correction (B * h + n) = 0 := by
      apply sum_eq_zero
      intro n _
      simp [correction]
    rw [hzero, add_zero, sum_blocks, mul_sum]
    apply sum_congr rfl
    intro j hj
    calc
      _ = ∑ _r ∈ range h, (w j ^ 2 - 1) := by
        apply sum_congr rfl
        intro r hr
        simp [correction, block_lt (mem_range.mp hj) (mem_range.mp hr),
          block_div hpos (mem_range.mp hr)]
      _ = _ := by simp [sum_const, nsmul_eq_mul, mul_sub]
  rw [sum_congr rfl hsplit, sum_add_distrib, sum_add_distrib, sum_range_reflect, hcorrection]
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
  ring

/-- The squared norm in the form used by Hou–Zhao's master inequality. -/
theorem sum_table_sq_normalized (hpos : 0 < h) (hm : 0 < m) (hN : 2 * ((L * m) * h) ≤ N) :
    ∑ n ∈ range (N + m * h - 1), table N m h (L * m) w n ^ 2 =
      (N : ℝ) - 1 +
        (1 + 2 * ((∑ j ∈ range (L * m), w j ^ 2) / m - L)) * ((m : ℝ) * h) := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [sum_table_sq hpos hm hN, Nat.cast_sub (show 1 ≤ N + m * h by have := Nat.mul_pos hm hpos; omega), sum_sub_distrib]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, sum_const, card_range, nsmul_eq_mul, mul_one]
  field_simp
  ring

end ErdosSwarm.Erdos30

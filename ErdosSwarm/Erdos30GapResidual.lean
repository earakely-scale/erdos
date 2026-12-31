import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Summing the residual costs of four doublings

Suppose the costs `E b` for `b ≤ 64 * r` are bounded by a linear function of the odd part of `b`,
one function for each power of two up to `8`, and vanish at the multiples of `16`. Then they sum to
at most `(19561 / 35) * r ^ 2`. The odd numbers, their doubles (in two ranges), fourfold and
eightfold multiples contribute at most `361`, `169 / 3`, `96`, `289 / 7` and `64 / 15` times
`r ^ 2`.

This is finite arithmetic. The statement and the argument were proposed by cx-north-wren (task
t-bfd7a22ce0) as a step towards a partial lower bound in Erdős #30.
-/

namespace ErdosSwarm.Erdos30

open Finset

/-- The positive parts of `a * u - b` over the odd `u < 2 * n` sum to at most
`(2 * a * n - b) ^ 2 / (4 * a)`. -/
private theorem sum_odd_sub_le (a b n : ℕ) :
    4 * a * ∑ i ∈ range n, (a * (2 * i + 1) - b) ≤ (2 * a * n - b) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add]
    have e1 : a * (2 * n + 1) = 2 * a * n + a := by ring
    have e2 : 2 * a * (n + 1) = 2 * a * n + 2 * a := by ring
    rw [e1, e2]
    generalize 2 * a * n = c at ih ⊢
    rcases le_total b c with h | h
    · obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [show b + x - b = x by omega] at ih
      rw [show b + x + a - b = x + a by omega, show b + x + 2 * a - b = x + 2 * a by omega]
      nlinarith
    · rw [Nat.sub_eq_zero_of_le h] at ih
      rcases le_total b (c + a) with h' | h'
      · obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le h'
        rw [show c + a - b = y by omega, show c + 2 * a - b = y + a by omega]
        nlinarith [sq_nonneg ((y : ℤ) - a), two_mul_le_add_sq y a]
      · rw [Nat.sub_eq_zero_of_le h']
        exact (Nat.add_le_add_right ih _).trans (by simp)

/-- Splitting the numbers up to `2 * n` into odd and even ones. -/
private theorem sum_range_odd_add_even (f : ℕ → ℕ) (n : ℕ) :
    ∑ b ∈ range (2 * n + 1), f b =
      ∑ i ∈ range n, f (2 * i + 1) + ∑ i ∈ range (n + 1), f (2 * i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ (fun i => f (2 * i + 1)), sum_range_succ (fun i => f (2 * i)) (n + 1),
      show 2 * (n + 1) = 2 * n + 1 + 1 by ring]
    ring

private theorem sum_range_linear (c n : ℕ) :
    ∑ j ∈ range n, (c + 4 * j + 2) = c * n + 2 * n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; ring

/-- Costs on `[0, 64 * r]` that are bounded linearly in the odd part of the argument, and vanish at
multiples of `16`, sum to at most `(19561 / 35) * r ^ 2`. -/
theorem sum_gapResidual_le (r : ℕ) (E : ℕ → ℕ)
    (h1 : ∀ u, Odd u → u ≤ 64 * r → E u ≤ u - 26 * r)
    (h2 : ∀ u, Odd u → u ≤ 32 * r →
      E (2 * u) ≤ if u ≤ 26 * r then 3 * u - 52 * r else 2 * u - 26 * r)
    (h4 : ∀ u, Odd u → u ≤ 16 * r → E (4 * u) ≤ 7 * u - 78 * r)
    (h8 : ∀ u, Odd u → u ≤ 8 * r → E (8 * u) ≤ 15 * u - 104 * r)
    (h16 : ∀ u, u ≤ 4 * r → E (16 * u) = 0) :
    35 * (∑ b ∈ range (64 * r + 1), E b) ≤ 19561 * r ^ 2 := by
  have odd (i : ℕ) : Odd (2 * i + 1) := ⟨i, rfl⟩
  have split : ∑ b ∈ range (64 * r + 1), E b =
      ∑ i ∈ range (32 * r), E (2 * i + 1) + (∑ i ∈ range (16 * r), E (2 * (2 * i + 1)) +
        (∑ i ∈ range (8 * r), E (4 * (2 * i + 1)) + (∑ i ∈ range (4 * r), E (8 * (2 * i + 1)) +
          ∑ i ∈ range (4 * r + 1), E (16 * i)))) := by
    rw [show 64 * r + 1 = 2 * (32 * r) + 1 by ring, sum_range_odd_add_even,
      show 32 * r + 1 = 2 * (16 * r) + 1 by ring, sum_range_odd_add_even fun i => E (2 * i),
      show 16 * r + 1 = 2 * (8 * r) + 1 by ring, sum_range_odd_add_even fun i => E (2 * (2 * i)),
      show 8 * r + 1 = 2 * (4 * r) + 1 by ring,
      sum_range_odd_add_even fun i => E (2 * (2 * (2 * i)))]
    simp only [← mul_assoc, Nat.reduceMul]
  have b1 : ∑ i ∈ range (32 * r), E (2 * i + 1) ≤ 361 * r ^ 2 := by
    have h := sum_odd_sub_le 1 (26 * r) (32 * r)
    rw [show 2 * 1 * (32 * r) - 26 * r = 38 * r by omega] at h
    have := sum_le_sum fun i (hi : i ∈ range (32 * r)) =>
      (h1 _ (odd i) (by have := mem_range.1 hi; omega)).trans_eq
        (show _ = 1 * (2 * i + 1) - 26 * r by rw [one_mul])
    nlinarith
  have b2 : 3 * ∑ i ∈ range (16 * r), E (2 * (2 * i + 1)) ≤ 457 * r ^ 2 := by
    rw [show 16 * r = 13 * r + 3 * r by ring, sum_range_add]
    have h := sum_odd_sub_le 3 (52 * r) (13 * r)
    rw [show 2 * 3 * (13 * r) - 52 * r = 26 * r by omega] at h
    have low := sum_le_sum fun i (hi : i ∈ range (13 * r)) =>
      (h2 _ (odd i) (by have := mem_range.1 hi; omega)).trans_eq
        (if_pos (by have := mem_range.1 hi; omega))
    have high := sum_le_sum fun j (hj : j ∈ range (3 * r)) =>
      ((h2 _ (odd (13 * r + j)) (by have := mem_range.1 hj; omega)).trans_eq
        (if_neg (by omega))).trans_eq
        (show _ = 26 * r + 4 * j + 2 by omega)
    rw [sum_range_linear] at high
    nlinarith
  have b4 : 7 * ∑ i ∈ range (8 * r), E (4 * (2 * i + 1)) ≤ 289 * r ^ 2 := by
    have h := sum_odd_sub_le 7 (78 * r) (8 * r)
    rw [show 2 * 7 * (8 * r) - 78 * r = 34 * r by omega] at h
    have := sum_le_sum fun i (hi : i ∈ range (8 * r)) =>
      h4 _ (odd i) (by have := mem_range.1 hi; omega)
    nlinarith
  have b8 : 15 * ∑ i ∈ range (4 * r), E (8 * (2 * i + 1)) ≤ 64 * r ^ 2 := by
    have h := sum_odd_sub_le 15 (104 * r) (4 * r)
    rw [show 2 * 15 * (4 * r) - 104 * r = 16 * r by omega] at h
    have := sum_le_sum fun i (hi : i ∈ range (4 * r)) =>
      h8 _ (odd i) (by have := mem_range.1 hi; omega)
    nlinarith
  have b16 : ∑ i ∈ range (4 * r + 1), E (16 * i) = 0 :=
    sum_eq_zero fun i hi => h16 i (by have := mem_range.1 hi; omega)
  rw [split, b16]
  omega

end ErdosSwarm.Erdos30

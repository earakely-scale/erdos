import FormalConjectures.ErdosProblems.«477»

/-!
# Erdős Problem 477, `variants.degree_two_dvd_condition_b_ne_zero`

For `f = a X² + b X + c` with `a ≠ 0`, `b ≠ 0` and `a ∣ b`, there is no `A ⊆ ℤ` such that
every integer is `x + f(k)` for exactly one pair `(x, f(k))` with `x ∈ A`.

Proof. Write `b = a m`. Then `f(k + m) - f(k) = 2 b (k + m)`, so every multiple of `2 b` is a
difference of two values of `f`. If `x, y ∈ A` and `x - y = f(k + m) - f(k)`, then
`x + f(k) = y + f(k + m)`, and uniqueness gives `x = y`. So distinct elements of `A` differ
mod `2 b`, and `A` is finite. But `f ≥ c - b²` when `a > 0` and `f ≤ c + b²` when `a < 0`.
So any `z` below `min A + c - b²` (or above `max A + c + b²`) has no representation.

* `eval_quad`: the value of `a • X ^ 2 + b • X + C c` at `k`.
* `eval_quad_add_sub`: `f(k + m) - f(k) = 2 b (k + m)` when `b = a m`.
* `eq_of_add_eval_eq`: for any `f`, uniqueness forces `x = y` from `x + f(j) = y + f(k)`.
* `finite_of_dvd_sub`: a set whose distinct elements differ mod `N ≠ 0` is finite.
* `not_uniqueRep_quad`: no `A` has unique representations.
* `degree_two_dvd_condition_b_ne_zero`: the FC statement, taken by `type_of%`.
-/

namespace ErdosSwarm.Erdos477

open Polynomial Set

/-- The value of `a • X ^ 2 + b • X + C c` at `k`. -/
theorem eval_quad (a b c k : ℤ) :
    (a • X ^ 2 + b • X + C c : ℤ[X]).eval k = a * k ^ 2 + b * k + c := by
  simp

/-- When `b = a m`, the values at `k + m` and `k` differ by `2 b (k + m)`. -/
theorem eval_quad_add_sub {a b c m : ℤ} (hm : b = a * m) (k : ℤ) :
    (a • X ^ 2 + b • X + C c : ℤ[X]).eval (k + m) - (a • X ^ 2 + b • X + C c : ℤ[X]).eval k =
      2 * b * (k + m) := by
  rw [eval_quad, eval_quad]
  linear_combination (-(m + 2 * k)) * hm

/-- For any `f`, if every integer has exactly one representation `x + f(k)` with `x ∈ A`, then
`x + f(j) = y + f(k)` with `x, y ∈ A` forces `x = y`. -/
theorem eq_of_add_eval_eq {f : ℤ[X]} {A : Set ℤ}
    (h : ∀ z, ∃! p ∈ A ×ˢ Set.range f.eval, z = p.1 + p.2) {x y j k : ℤ} (hx : x ∈ A)
    (hy : y ∈ A) (hxy : x + f.eval j = y + f.eval k) : x = y := by
  obtain ⟨p, -, huniq⟩ := h (x + f.eval j)
  have h1 : (x, f.eval j) = p := huniq _ ⟨Set.mk_mem_prod hx ⟨j, rfl⟩, rfl⟩
  have h2 : (y, f.eval k) = p := huniq _ ⟨Set.mk_mem_prod hy ⟨k, rfl⟩, hxy⟩
  exact (Prod.ext_iff.1 (h1.trans h2.symm)).1

/-- A set of integers whose elements are pairwise distinct mod `N ≠ 0` is finite. -/
theorem finite_of_dvd_sub {A : Set ℤ} {N : ℤ} (hN : N ≠ 0)
    (h : ∀ x ∈ A, ∀ y ∈ A, N ∣ y - x → x = y) : A.Finite := by
  refine Set.Finite.of_finite_image (f := fun x => x % N) ?_ ?_
  · refine (Set.finite_Ico 0 (N.natAbs : ℤ)).subset ?_
    rintro _ ⟨x, -, rfl⟩
    exact ⟨Int.emod_nonneg x hN, Int.emod_lt x hN⟩
  · intro x hx y hy hxy
    exact h x hx y hy (Int.ModEq.dvd hxy)

/-- No `A ⊆ ℤ` represents every integer uniquely as `x + f(k)` with `f = a X² + b X + c`,
`a ≠ 0`, `b ≠ 0` and `a ∣ b`. -/
theorem not_uniqueRep_quad {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ∣ b) (A : Set ℤ) :
    ¬ ∀ z, ∃! p ∈ A ×ˢ Set.range (a • X ^ 2 + b • X + C c : ℤ[X]).eval, z = p.1 + p.2 := by
  intro h
  obtain ⟨m, hm⟩ := hab
  -- Distinct elements of `A` differ mod `2 b`.
  have hfin : A.Finite := by
    refine finite_of_dvd_sub (N := 2 * b) (by omega) fun x hx y hy hdvd => ?_
    obtain ⟨j, hj⟩ := hdvd
    refine eq_of_add_eval_eq h hx hy (j := j) (k := j - m) ?_
    have := eval_quad_add_sub (c := c) hm (j - m)
    rw [sub_add_cancel] at this
    linear_combination this - hj
  -- Every representation `z = x + f(k)` has `x ∈ A`, so `z` is bounded by `A` and `f`.
  have hrep : ∀ z, ∃ x ∈ A, ∃ k : ℤ, z = x + (a * k ^ 2 + b * k + c) := fun z => by
    obtain ⟨p, ⟨hp, hz⟩, -⟩ := h z
    obtain ⟨hx, k, hk⟩ := Set.mem_prod.1 hp
    exact ⟨p.1, hx, k, by rw [hz, ← hk]; exact congrArg (p.1 + ·) (eval_quad a b c k)⟩
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · obtain ⟨U, hU⟩ := hfin.bddAbove
    obtain ⟨x, hx, k, hz⟩ := hrep (U + c + b ^ 2 + 1)
    have hxU : x ≤ U := hU hx
    nlinarith [sq_nonneg k, sq_nonneg (k - b), sq_nonneg b,
      mul_nonneg (show (0 : ℤ) ≤ -a - 1 by omega) (sq_nonneg k)]
  · obtain ⟨L, hL⟩ := hfin.bddBelow
    obtain ⟨x, hx, k, hz⟩ := hrep (L + c - b ^ 2 - 1)
    have hLx : L ≤ x := hL hx
    nlinarith [sq_nonneg k, sq_nonneg (k + b), sq_nonneg b,
      mul_nonneg (show (0 : ℤ) ≤ a - 1 by omega) (sq_nonneg k)]

/-- **Erdős #477, `variants.degree_two_dvd_condition_b_ne_zero`**: for `f = a X² + b X + c` with
`a ≠ 0`, `b ≠ 0` and `a ∣ b`, no `A ⊆ ℤ` represents every integer uniquely as `x + f(k)`. -/
theorem degree_two_dvd_condition_b_ne_zero :
    type_of% @_root_.Erdos477.erdos_477.variants.degree_two_dvd_condition_b_ne_zero := by
  intro a b c ha hb hab f A
  by_contra hcon
  exact not_uniqueRep_quad ha hb hab A fun z => not_not.1 fun hz => hcon ⟨z, hz⟩

end ErdosSwarm.Erdos477

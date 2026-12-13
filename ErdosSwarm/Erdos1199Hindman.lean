import FormalConjectures.ErdosProblems.«1199»

/-!
# Erdős #1199: a 3-colouring of ℕ with no infinite set whose `A + A` is monochromatic

Formal Conjectures states `erdos_1199.variants.three` (Hindman [Hi79]): there is a colouring
`ℕ → Fin 3` such that for every infinite `A ⊆ ℕ` the sumset `A + A` (sums `a + a` included)
meets two different colours.

We colour `n` by its two leading binary digits. Let `L = ⌊log₂ n⌋` and let `β(n) = 1` when the
digit below the leading one is `1`, that is when `3 · 2 ^ L ≤ 2 n`, and `β(n) = 0` otherwise.
The colour is `(L + 2 β(n)) mod 3`.

Key step (`color_add_ne`): if `1 ≤ a` and `4 a ≤ b`, then `a + b` and `b + b` get different
colours. Write `P = 2 ^ ⌊log₂ b⌋`, so `P ≤ b < 2 P` and `a < P / 2`. The number `b + b` has
leading exponent `L + 1` and the same second digit as `b`.
* If `a + b < 2 P`, then `a + b` has leading exponent `L`, and its second digit is at least that
  of `b`, since `a + b ≥ b`. The colours are `L + 2 β'` and `L + 1 + 2 β(b)` with
  `β' ≥ β(b)`, and these differ mod 3.
* If `a + b ≥ 2 P`, then `a + b < 2 P + P / 2`, so it has leading exponent `L + 1` and second
  digit `0`. Also `b > 3 P / 2`, so `β(b) = 1`. The colours are `L + 1` and `L + 3`.

An infinite `A` contains some `a ≥ 1` and then some `b ≥ 4 a`. Both `a + b` and `b + b` lie in
`A + A`.
-/

namespace ErdosSwarm.Erdos1199

open Pointwise

/-- Twice the second binary digit of `n`: `2` when `3 · 2 ^ ⌊log₂ n⌋ ≤ 2 n`, else `0`. -/
def hi (n : ℕ) : ℕ := if 3 * 2 ^ Nat.log 2 n ≤ 2 * n then 2 else 0

/-- Hindman-type colouring: `(⌊log₂ n⌋ + 2 · (second binary digit of n)) mod 3`. -/
def color (n : ℕ) : Fin 3 := ⟨(Nat.log 2 n + hi n) % 3, Nat.mod_lt _ (by norm_num)⟩

/-- The binary logarithm from two-sided bounds. -/
theorem log_eq_of_bounds {n L : ℕ} (h₁ : 2 ^ L ≤ n) (h₂ : n < 2 * 2 ^ L) :
    Nat.log 2 n = L := by
  have hp : 0 < 2 ^ L := pow_pos (by norm_num) L
  rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩), pow_succ]
  exact ⟨h₁, by omega⟩

/-- For `1 ≤ a` and `4 a ≤ b`, the sums `a + b` and `b + b` get different colours. -/
theorem color_add_ne {a b : ℕ} (ha : 1 ≤ a) (hab : 4 * a ≤ b) :
    color (a + b) ≠ color (b + b) := by
  have hb0 : b ≠ 0 := by omega
  have h₁ : 2 ^ Nat.log 2 b ≤ b := Nat.pow_log_le_self 2 hb0
  have h₂ : b < 2 * 2 ^ Nat.log 2 b := by
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) b
    rwa [pow_succ, mul_comm] at this
  have hbb : Nat.log 2 (b + b) = Nat.log 2 b + 1 :=
    log_eq_of_bounds (by rw [pow_succ]; omega) (by rw [pow_succ]; omega)
  intro hc
  have hv : (Nat.log 2 (a + b) + hi (a + b)) % 3 = (Nat.log 2 (b + b) + hi (b + b)) % 3 :=
    congrArg Fin.val hc
  unfold hi at hv
  rw [hbb, pow_succ] at hv
  rcases lt_or_ge (a + b) (2 * 2 ^ Nat.log 2 b) with h | h
  · rw [log_eq_of_bounds (n := a + b) (by omega) h] at hv
    split_ifs at hv <;> omega
  · rw [log_eq_of_bounds (n := a + b) (L := Nat.log 2 b + 1) (by rw [pow_succ]; omega)
      (by rw [pow_succ]; omega), pow_succ] at hv
    split_ifs at hv <;> omega

/-- **Erdős #1199, three colours** (Hindman): some 3-colouring of `ℕ` gives no infinite `A`
with `A + A` monochromatic. This is FC's `erdos_1199.variants.three`. -/
theorem three : ∃ (color : ℕ → Fin 3), ∀ (A : Set ℕ),
    A.Infinite → ∃ n ∈ (A+A), ∃ m ∈ (A+A), color n ≠ color m := by
  refine ⟨color, fun A hA => ?_⟩
  obtain ⟨a, haA, ha⟩ := hA.exists_gt 0
  obtain ⟨b, hbA, hb⟩ := hA.exists_gt (4 * a)
  exact ⟨a + b, Set.add_mem_add haA hbA, b + b, Set.add_mem_add hbA hbA,
    color_add_ne ha hb.le⟩

/-- The Formal Conjectures statement, verbatim. -/
theorem erdos_1199_variants_three : type_of% @_root_.Erdos1199.erdos_1199.variants.three :=
  three

end ErdosSwarm.Erdos1199

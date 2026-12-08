import FormalConjectures.ErdosProblems.«1148»

/-!
# Erdős #1148: the weaker form `max(x², y², z²) ≤ n + 2√n`

FC `Erdos1148.erdos_1148.variants.weaker` (category `research solved`): every `n` is
`x ^ 2 + y ^ 2 - z ^ 2` (ℕ subtraction) with `x ^ 2, y ^ 2, z ^ 2 ≤ n + 2 √n`.

Write `a = ⌊√n⌋` and `n = a ^ 2 + r` with `0 ≤ r ≤ 2a`.
* `r = 0`: `n = a ^ 2 + 0 ^ 2 - 0 ^ 2`.
* `r = 2t + 1` odd: `n = a ^ 2 + (t + 1) ^ 2 - t ^ 2`, and `t + 1 ≤ a`.
* `r = 2t + 2` even and positive: `n = (a + 1) ^ 2 + s ^ 2 - (s + 1) ^ 2` with `s = a - t - 1`,
  and `(a + 1) ^ 2 = n + 2a + 1 - r ≤ n + 2a - 1 < n + 2 √n`.
Every other square is at most `a ^ 2 ≤ n`.
-/

namespace ErdosSwarm.Erdos1148

/-- The integer decomposition behind the weaker form: with `a = ⌊√n⌋`, all three squares are at
most `n + 2a`. -/
theorem exists_sq_add_sq_sub_sq (n : ℕ) :
    ∃ x y z : ℕ, n = x ^ 2 + y ^ 2 - z ^ 2 ∧
      x ^ 2 ≤ n + 2 * Nat.sqrt n ∧ y ^ 2 ≤ n + 2 * Nat.sqrt n ∧ z ^ 2 ≤ n + 2 * Nat.sqrt n := by
  have h1 := Nat.sqrt_le n
  have h2 := Nat.lt_succ_sqrt n
  generalize Nat.sqrt n = a at h1 h2 ⊢
  obtain ⟨r, rfl⟩ : ∃ r, n = a * a + r := ⟨n - a * a, by omega⟩
  have hr2 : r ≤ 2 * a := by nlinarith
  rcases Nat.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · rcases Nat.eq_zero_or_pos t with rfl | hpos
    · refine ⟨a, 0, 0, ?_, ?_, ?_, ?_⟩
      · simp [sq]
      · nlinarith
      · simp
      · simp
    · -- r = 2t with t ≥ 1: x = a + 1, y = s, z = s + 1, where a = s + t
      obtain ⟨s, rfl⟩ : ∃ s, a = s + t := ⟨a - t, by omega⟩
      refine ⟨s + t + 1, s, s + 1, ?_, ?_, ?_, ?_⟩
      · have : (s + t + 1) ^ 2 + s ^ 2 = (s + t) * (s + t) + (t + t) + (s + 1) ^ 2 := by ring
        exact (Nat.sub_eq_of_eq_add this).symm
      · nlinarith
      · nlinarith
      · nlinarith
  · -- r = 2t + 1: x = a, y = t + 1, z = t
    have hta : t + 1 ≤ a := by omega
    have hsq := Nat.mul_le_mul hta hta
    refine ⟨a, t + 1, t, ?_, ?_, ?_, ?_⟩
    · have : a ^ 2 + (t + 1) ^ 2 = a * a + (2 * t + 1) + t ^ 2 := by ring
      exact (Nat.sub_eq_of_eq_add this).symm
    · nlinarith
    · nlinarith
    · nlinarith

/-- **Erdős #1148, weaker form** (FC `erdos_1148.variants.weaker`). -/
theorem weaker : ∀ n, _root_.Erdos1148.erdos_1148_weaker_prop n := by
  intro n
  obtain ⟨x, y, z, hn, hx, hy, hz⟩ := exists_sq_add_sq_sub_sq n
  have hs : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := Real.nat_sqrt_le_real_sqrt
  have key : ∀ w : ℕ, w ^ 2 ≤ n + 2 * Nat.sqrt n → (w ^ 2 : ℝ) ≤ n + 2 * Real.sqrt n := by
    intro w hw
    have : ((w ^ 2 : ℕ) : ℝ) ≤ ((n + 2 * Nat.sqrt n : ℕ) : ℝ) := by exact_mod_cast hw
    push_cast at this
    linarith
  exact ⟨x, y, z, hn, key x hx, key y hy, key z hz⟩

end ErdosSwarm.Erdos1148

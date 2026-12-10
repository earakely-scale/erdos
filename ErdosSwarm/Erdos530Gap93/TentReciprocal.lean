import ErdosSwarm.Erdos530Gap93.RowParameters
import ErdosSwarm.Erdos530Gap93.CombinedDecoder

/-!
# Exact reciprocal division for the packed tents of the 93/100 certificate

This is the scalar fact behind `CombinedDecoder.window`. To get `⌊w z / d⌋` with `d = 1024 k²`
for a lane value `z` without dividing, it multiplies by `w · ⌈2^68 / d⌉` and shifts right
by `68`. `mul_ceilRecip_div` shows that the rounded-up reciprocal gives exact floor division
`⌊A / d⌋` whenever `A · d < 2^b`. Extracting the lanes of the packed product is a separate step.

`tent_reciprocal` applies it with `b = 68`, `U = 65536` and `A = w · z` to the five broad
tents `RowParameters.tents` and the trial tent `(146, 737)`, for every lane value
`z ≤ 5 U k²`. That is the largest overlap of a width-`k` tent with charges of at most `5U`:
the tent's weights sum to `k²`. It also bounds the product by `2^86`. `window_shift` restates
the identity for the multiplier stored by `CombinedDecoder.tentTable`.
-/

namespace ErdosSwarm.Erdos530Gap93

/-- Multiplying by `⌈2^b / d⌉` and shifting right by `b` divides exactly by `d`,
provided `A · d < 2^b`. This includes `A = 0` and `d = 1`. -/
theorem mul_ceilRecip_div (A d b : ℕ) (hd : 0 < d) (h : A * d < 2 ^ b) :
    A * ((2 ^ b + d - 1) / d) / 2 ^ b = A / d := by
  have hN : 0 < 2 ^ b := Nat.two_pow_pos b
  set m := (2 ^ b + d - 1) / d with hm
  set N := 2 ^ b with hNdef
  have h1 : d * m + (N + d - 1) % d = N + d - 1 := Nat.div_add_mod (N + d - 1) d
  have h2 : (N + d - 1) % d < d := Nat.mod_lt _ hd
  -- `m` is the rounded-up quotient: `N ≤ m d < N + d`.
  have hlo : N ≤ d * m := by omega
  have hhi : d * m < N + d := by omega
  have hq : d * (A / d) + A % d = A := Nat.div_add_mod A d
  have hr : A % d < d := Nat.mod_lt _ hd
  apply Nat.div_eq_of_lt_le
  · -- `⌊A/d⌋ · N ≤ A · m`, after multiplying both sides by `d`.
    refine Nat.le_of_mul_le_mul_left ?_ hd
    calc d * (A / d * N) = (d * (A / d)) * N := by ring
      _ ≤ A * N := Nat.mul_le_mul_right _ (by omega)
      _ ≤ A * (d * m) := Nat.mul_le_mul_left _ hlo
      _ = d * (A * m) := by ring
  · -- `A · m < (⌊A/d⌋ + 1) · N`, after multiplying both sides by `d`.
    refine Nat.lt_of_mul_lt_mul_left (a := d) ?_
    have hA : A * (d * m) + A ≤ A * N + A * d := by
      have : A * (d * m + 1) ≤ A * (N + d) := Nat.mul_le_mul_left _ (by omega)
      linarith [this]
    have hB : (A + 1) * N ≤ (d * (A / d) + d) * N := Nat.mul_le_mul_right _ (by omega)
    calc d * (A * m) = A * (d * m) := by ring
      _ ≤ A * N + A * d := by omega
      _ < A * N + N := by omega
      _ = (A + 1) * N := by ring
      _ ≤ (d * (A / d) + d) * N := hB
      _ = d * ((A / d + 1) * N) := by ring

/-- The six packed tents: the trial tent `(146, 737)` and the five broad tents. -/
theorem tent_reciprocal (k w : ℕ) (hkw : (k, w) ∈ (146, 737) :: tents) (z : ℕ)
    (hz : z ≤ 5 * 65536 * k ^ 2) :
    w * z * ((2 ^ 68 + 1024 * k ^ 2 - 1) / (1024 * k ^ 2)) / 2 ^ 68 = w * z / (1024 * k ^ 2) ∧
      w * z * ((2 ^ 68 + 1024 * k ^ 2 - 1) / (1024 * k ^ 2)) < 2 ^ 86 := by
  simp only [tents, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hkw
  rcases hkw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · refine ⟨mul_ceilRecip_div _ _ 68 (by norm_num) ?_, ?_⟩ <;> norm_num at hz ⊢ <;> omega

/-- `tent_reciprocal` for the multiplier `(tentTable k w).2 = w · ⌈2^68 / (1024 k²)⌉` that
`CombinedDecoder.window` multiplies a lane `z` by before shifting right by `68`. -/
theorem window_shift (k w : ℕ) (hkw : (k, w) ∈ (146, 737) :: tents) (z : ℕ)
    (hz : z ≤ 5 * 65536 * k ^ 2) :
    (z * (CombinedDecoder.tentTable k w).2) >>> 68 = w * z / (1024 * k ^ 2) ∧
      z * (CombinedDecoder.tentTable k w).2 < 2 ^ 86 := by
  have h := tent_reciprocal k w hkw z hz
  have e : z * (CombinedDecoder.tentTable k w).2 =
      w * z * ((2 ^ 68 + 1024 * k ^ 2 - 1) / (1024 * k ^ 2)) := by
    simp only [CombinedDecoder.tentTable]; ring
  rw [Nat.shiftRight_eq_div_pow, e]
  exact h

/-- The tents in `CombinedDecoder` are the accepted `RowParameters.tents`. -/
theorem windows_eq_tents : CombinedDecoder.windows = tents := rfl

end ErdosSwarm.Erdos530Gap93

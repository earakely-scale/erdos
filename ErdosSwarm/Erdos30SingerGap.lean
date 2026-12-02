import ErdosSwarm.Erdos30RuzsaGap
import ErdosSwarm.Singer

/-!
# Cutting Singer's set at its largest gap: `h N > √N + c` infinitely often for `c < 5/4`

This file proves partial lower bounds for Erdős Problem #30. It does not prove the open problem.

For an odd prime `q`, put `k = q + 1`. Singer's construction
(`exists_singer_sidon_of_finrank_three`, applied to `ZMod q ⊆ GaloisField q 3`) gives a Sidon
set of size `k` in `ZMod m`, where `m = q² + q + 1 = k² - k + 1`. By
`exists_translate_val_lt_of_isSidon`, the largest cyclic gap `G` satisfies
`2kG ≥ 2m + k(k-1) = 3k² - 3k + 2`. Because `k` is even, rounding up gives `G ≥ 3(k/2) - 1`.
So a translate fits into an interval of length `m + 1 - G ≤ k² + 3 - 5(k/2)`, and
`k ≤ h (k² + 3 - 5(k/2))`.

For fixed `c < 5/4`, `(k - c)² - (k² - 5k/2 + 3) = (5/2 - 2c)k + c² - 3` is eventually
positive. The primes are unbounded, so `√N + c < h N` holds for infinitely many `N`.
This improves the constant `1/4` from `frequently_sqrt_add_quarter_lt_h`.

Status: Lean-checked and unconditional, for partial lower bounds only.
-/

namespace ErdosSwarm.Erdos30

open Finset Filter

local notation "h" => _root_.Erdos30.h

/-- Singer's set for an odd prime `q`, cut at its largest cyclic gap, puts `k = q + 1` Sidon
points in an interval of length `k² + 3 - 5(k/2)`. -/
theorem succ_prime_le_h_singer_gap (q : ℕ) (hq : q.Prime) (hq3 : 3 ≤ q) :
    q + 1 ≤ h ((q + 1) ^ 2 + 3 - 5 * ((q + 1) / 2)) := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  have H := exists_singer_sidon_of_finrank_three (ZMod q) (GaloisField q 3)
    (GaloisField.finrank q (by norm_num))
  dsimp only at H
  rw [Nat.card_zmod] at H
  obtain ⟨S, hcard, hS⟩ := H
  obtain ⟨i, rfl⟩ : ∃ i, q = 2 * i + 1 := by
    rcases hq.eq_two_or_odd' with h2 | ⟨i, hi⟩
    · omega
    · exact ⟨i, hi⟩
  have hi : 1 ≤ i := by omega
  have : NeZero ((2 * i + 1) ^ 2 + (2 * i + 1) + 1) := ⟨by positivity⟩
  obtain ⟨t, L, hLm, hval, hgap⟩ :=
    exists_translate_val_lt_of_isSidon S hS (by rw [hcard]; omega)
  rw [hcard] at hgap
  -- Name the gap so that the arithmetic below has no truncated subtraction in products.
  obtain ⟨G, hG⟩ : ∃ G, G = (2 * i + 1) ^ 2 + (2 * i + 1) + 1 + 1 - L := ⟨_, rfl⟩
  rw [← hG, show 2 * i + 1 + 1 - 1 = 2 * i + 1 by omega] at hgap
  have hGlow : 3 * i + 2 ≤ G := by
    by_contra hlt
    have hle : 2 * (2 * i + 1 + 1) * G ≤ 2 * (2 * i + 1 + 1) * (3 * i + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    nlinarith [hle, hgap]
  have hdiv : (2 * i + 1 + 1) / 2 = i + 1 := by omega
  have hsq : (2 * i + 1 + 1) ^ 2 = 4 * i ^ 2 + 8 * i + 4 := by ring
  have hm : (2 * i + 1) ^ 2 + (2 * i + 1) + 1 = 4 * i ^ 2 + 6 * i + 3 := by ring
  have hL : L ≤ (2 * i + 1 + 1) ^ 2 + 3 - 5 * ((2 * i + 1 + 1) / 2) := by
    rw [hdiv, hsq]
    omega
  calc
    2 * i + 1 + 1 = S.card := hcard.symm
    _ ≤ h L := card_le_h_of_translate_val_lt S hS t hval
    _ ≤ _ := h_mono hL

/-- For every `c < 5/4`, the largest Sidon subset of `[1, N]` has more than `√N + c` elements
for infinitely many `N`. This is a partial lower bound for Erdős #30, not the problem itself. -/
theorem frequently_sqrt_add_lt_h_of_lt_five_quarters :
    ∀ c : ℝ, c < 5 / 4 → ∃ᶠ N : ℕ in atTop, Real.sqrt N + c < (h N : ℝ) := by
  intro c hc
  have hd : 0 < 5 - 4 * c := by linarith
  obtain ⟨A, hA⟩ := exists_nat_gt (max ((4 * c - c ^ 2 - 2) / (5 - 4 * c)) c)
  rw [frequently_atTop]
  intro M
  obtain ⟨q, hqM, hq⟩ := Nat.exists_infinite_primes (2 * (M + A) + 3)
  obtain ⟨i, rfl⟩ : ∃ i, q = 2 * i + 1 := by
    rcases hq.eq_two_or_odd' with h2 | ⟨i, hi⟩
    · omega
    · exact ⟨i, hi⟩
  have hiA : A ≤ i := by omega
  have hdiv : (2 * i + 1 + 1) / 2 = i + 1 := by omega
  have hsq : (2 * i + 1 + 1) ^ 2 = 4 * i ^ 2 + 8 * i + 4 := by ring
  have hN : (2 * i + 1 + 1) ^ 2 + 3 - 5 * ((2 * i + 1 + 1) / 2) = 4 * i ^ 2 + 3 * i + 2 := by
    rw [hdiv, hsq]
    omega
  have hii : i ≤ i ^ 2 := by nlinarith
  refine ⟨4 * i ^ 2 + 3 * i + 2, by omega, ?_⟩
  have hbound : ((2 * i + 1 + 1 : ℕ) : ℝ) ≤ h (4 * i ^ 2 + 3 * i + 2) := by
    rw [← hN]
    exact_mod_cast succ_prime_le_h_singer_gap (2 * i + 1) hq (by omega)
  apply lt_of_lt_of_le _ hbound
  push_cast
  have hAi : (A : ℝ) ≤ i := by exact_mod_cast hiA
  have hi0 : (0 : ℝ) ≤ i := by positivity
  have hAc : c < A := lt_of_le_of_lt (le_max_right _ _) hA
  have hAq : (4 * c - c ^ 2 - 2) / (5 - 4 * c) < A := lt_of_le_of_lt (le_max_left _ _) hA
  rw [div_lt_iff₀ hd] at hAq
  have hlin : 4 * c - c ^ 2 - 2 < (5 - 4 * c) * i := by nlinarith
  rw [← lt_sub_iff_add_lt]
  apply (Real.sqrt_lt' (by linarith)).2
  nlinarith

/-- The smallest case: `q = 3`, `k = 4`, interval length `4² + 3 - 5·2 = 9`. -/
example : 4 ≤ h 9 := by
  simpa using succ_prime_le_h_singer_gap 3 Nat.prime_three le_rfl

/-- The case `c = 1`: `h N > √N + 1` infinitely often. -/
example : ∃ᶠ N : ℕ in atTop, Real.sqrt N + 1 < (h N : ℝ) :=
  frequently_sqrt_add_lt_h_of_lt_five_quarters 1 (by norm_num)

end ErdosSwarm.Erdos30

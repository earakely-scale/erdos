import ErdosSwarm.Erdos30CyclicGap
import ErdosSwarm.Erdos30GapLoss
import ErdosSwarm.Erdos30RuzsaGap
import ErdosSwarm.Singer

/-!
# Doubling Singer's sets: `h N > √N + 63/50` infinitely often

This file proves a partial lower bound for Erdős Problem #30. It does not prove the open problem.

For a prime power `q` put `k = q + 1`. Singer's construction gives `k`-point Sidon sets in `ZMod m`
for `m = q² + q + 1 = k² - k + 1`, which is odd. Fix `r = ⌈13k/150⌉`, and among these sets take one,
`S`, whose cyclic gaps have the least loss below `6r`. Its double `2S` is again a `k`-point Sidon
set, so its gaps lose at least as much, and `2S` has a gap `2d` only if `S` has the gap `d`. If all
gaps of `2S` were at most `k + 6r`, then `two_mul_sum_add_six_mul_sq_le` would give
`2m + 6r² ≤ 12rk + k(k + 1)`, which is false for `k ≥ 4000`. So `2S` has a gap of at least
`k + 6r + 1`, and cutting there puts `k` Sidon points in an interval of length
`k² + 1 - 2k - 6r < (k - 63/50)²`.

The argument was proposed by cx-north-wren (Erdős #30 discussion, entry 98867, and task
t-781463cd6a). It improves the constants `c < 5/4` of `frequently_sqrt_add_lt_h_of_lt_five_quarters`.

Status: Lean-checked and unconditional, for partial lower bounds only.
-/

namespace ErdosSwarm.Erdos30

open Finset Filter

local notation "h" => _root_.Erdos30.h

/-- If `ZMod m` has a `k`-point Sidon set, `m` is odd, and distinct gaps of size at most `k + 6r`
cannot add up to `m` across two dilates, then some `k`-point Sidon set in `ZMod m` has a gap larger
than `k + 6r`, and cutting there gives an interval of length `m - k - 6r`. -/
private theorem le_h_of_minimal_gapLoss {m k r : ℕ} [NeZero m] (hm : Odd m) (hk : 2 ≤ k)
    (hrk : 6 * r ≤ k) (hex : ∃ S : Finset (ZMod m), S.card = k ∧ IsSidon (S : Set (ZMod m)))
    (hbig : 12 * r * k + k * (k + 1) < 2 * m + 6 * r ^ 2) :
    k ≤ h (m - k - 6 * r) := by
  classical
  obtain ⟨S, hS, hmin⟩ := (univ.filter fun S : Finset (ZMod m) =>
      S.card = k ∧ IsSidon (S : Set (ZMod m))).exists_min_image
    (fun S => gapLoss (6 * r) (cyclicGaps S))
    (hex.imp fun S hS => mem_filter.2 ⟨mem_univ _, hS⟩)
  obtain ⟨hcard, hSidon⟩ := (mem_filter.1 hS).2
  have hcard₂ : (doubleSet S).card = k := (card_doubleSet hm S).trans hcard
  have hSidon₂ := isSidon_doubleSet hm hSidon
  have hk₂ : 2 ≤ (doubleSet S).card := hk.trans_eq hcard₂.symm
  obtain ⟨hgaps, hsumgaps⟩ := card_sum_cyclicGaps _ hSidon₂ hk₂
  obtain ⟨g, hg, hlt⟩ : ∃ g ∈ cyclicGaps (doubleSet S), k + 6 * r < g := by
    by_contra! hle
    have hsum := two_mul_sum_add_six_mul_sq_le _ _ r k (hgaps.trans hcard₂)
      hrk (fun d => mem_cyclicGaps_of_double hm)
      (hmin _ (mem_filter.2 ⟨mem_univ _, hcard₂, hSidon₂⟩)) hle
    rw [hsumgaps] at hsum
    omega
  obtain ⟨-, hgm, t, ht⟩ := cut_of_mem_cyclicGaps hg
  rw [← hcard₂]
  refine card_le_h_of_translate_val_lt _ hSidon₂ t fun x hx => (ht x hx).trans_le ?_
  omega

/-- **A Sidon set of size `k = q + 1` in an interval of length `k² + 1 - 2k - 6⌈13k/150⌉`**, for
every prime power `q` with `k ≥ 4000`. -/
theorem succ_primePow_le_h_double_singer (q : ℕ) (hq : IsPrimePow q) (hk : 4000 ≤ q + 1) :
    q + 1 ≤ h ((q + 1) ^ 2 + 1 - 2 * (q + 1) - 6 * ((13 * (q + 1) + 149) / 150)) := by
  obtain ⟨S, hcard, hS⟩ := exists_singer_sidon q hq
  have : NeZero (q ^ 2 + q + 1) := ⟨by positivity⟩
  have hodd : Odd (q ^ 2 + q + 1) := by
    rw [show q ^ 2 + q + 1 = q * (q + 1) + 1 by ring]
    exact (Nat.even_mul_succ_self q).add_one
  obtain ⟨r, hr⟩ : ∃ r, r = (13 * (q + 1) + 149) / 150 := ⟨_, rfl⟩
  have hlow : 13 * (q + 1) ≤ 150 * r := by omega
  have hupp : 150 * r ≤ 13 * (q + 1) + 149 := by omega
  have key := le_h_of_minimal_gapLoss (k := q + 1) (r := r) hodd (by omega) (by omega)
    ⟨S, hcard, hS⟩ (by nlinarith only [hlow, hupp, hk, Nat.mul_le_mul hlow hlow,
      Nat.mul_le_mul_right (q + 1) hupp, Nat.mul_le_mul_right (q + 1) hk])
  rw [← hr]
  convert key using 2
  have : (q + 1) ^ 2 = q ^ 2 + 2 * q + 1 := by ring
  omega

/-- **`h N > √N + 63/50` for infinitely many `N`.** This is a partial lower bound for Erdős #30, not
the problem itself. -/
theorem frequently_sqrt_add_lt_h_double_singer :
    ∃ᶠ N : ℕ in atTop, Real.sqrt N + 63 / 50 < (h N : ℝ) := by
  rw [frequently_atTop]
  intro M
  obtain ⟨q, hqM, hq⟩ := Nat.exists_infinite_primes (M + 4000)
  have hle := succ_primePow_le_h_double_singer q hq.isPrimePow (by omega)
  obtain ⟨N, hN⟩ : ∃ N, N = (q + 1) ^ 2 + 1 - 2 * (q + 1) - 6 * ((13 * (q + 1) + 149) / 150) :=
    ⟨_, rfl⟩
  rw [← hN] at hle
  have hsq : 4000 * q ≤ q ^ 2 := by nlinarith only [hqM]
  have hsq' : (q + 1) ^ 2 = q ^ 2 + 2 * q + 1 := by ring
  have hupp : 25 * N + 13 * (q + 1) ≤ 25 * q ^ 2 := by omega
  refine ⟨N, by omega, lt_of_lt_of_le ?_ (Nat.cast_le.2 hle)⟩
  have huppR : 25 * (N : ℝ) + 13 * (q + 1) ≤ 25 * (q : ℝ) ^ 2 := by exact_mod_cast hupp
  have hq0 : (4000 : ℝ) ≤ q := by exact_mod_cast (by omega : 4000 ≤ q)
  push_cast
  rw [← lt_sub_iff_add_lt]
  exact (Real.sqrt_lt' (by linarith)).2 (by nlinarith only [huppR, hq0])

end ErdosSwarm.Erdos30

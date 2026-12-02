import ErdosSwarm.Erdos530Mono

/-!
# An all-size Sidon subset bound from Bertrand's postulate

Dohyun Park obtained the coefficient `6√7/49 = 6/(7√7)` with additive loss
`4` in Theorem 2 of *Sidon subsets of finite real sets*
(https://doi.org/10.5281/zenodo.24528338, `paper/main.tex`) and formalized it
in Lean (`StrongBertrand.lean` and `Peak.lean`). The bound here gives the
smaller additive loss `64/49` for Formal Conjectures' `ell` on real sets.

For a prime near `x * √N`, the leading coefficient in `ell_ge_prime` is
`1 / (2 * x) - 1 / (8 * x^3)`. On the Bertrand interval `[a, 2*a]`, the best
guarantee from this leading term is obtained at `a = √7/4`. The two endpoints
then give the same value, and the factorization in `leading_score_sub` shows
that the score exceeds this value precisely in the interior. Every other
Bertrand interval has an endpoint outside this interval.
-/

namespace ErdosSwarm.Erdos530Mono

open Erdos530FC

private theorem leading_score_sub (p t : ℝ) (hp : p ≠ 0) :
    ((16 / 7) * t ^ 2) / (2 * p) - ((16 / 7) * t ^ 2) ^ 2 / (8 * p ^ 3) -
        (24 / 49) * t =
      ((8 / 49) * t * (p - t) * (2 * t - p) * (3 * p + 2 * t)) / p ^ 3 := by
  field_simp
  ring

/-- Bertrand's postulate and the cyclic compression bound give a Sidon subset of size
at least `(6 √7 / 49) √N − 64/49` in every `N`-element real set. -/
theorem ell_ge_bertrand (N : ℕ) :
    (6 * Real.sqrt 7 / 49) * Real.sqrt N - 64 / 49 ≤ (ell N : ℝ) := by
  let t := (Real.sqrt 7 / 4) * Real.sqrt N
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hcoeff : (6 * Real.sqrt 7 / 49) * Real.sqrt N = (24 / 49) * t := by
    dsimp [t]
    ring
  rw [hcoeff]
  by_cases ht1 : 1 ≤ t
  · obtain ⟨p, hp, htp, hpt⟩ := Nat.exists_prime_lt_and_le_two_mul ⌊t⌋₊
      (Nat.floor_pos.mpr ht1).ne'
    have hlo : t ≤ (p : ℝ) := (Nat.lt_of_floor_lt htp).le
    have hhi : (p : ℝ) ≤ 2 * t := by
      have hcast : (p : ℝ) ≤ 2 * (⌊t⌋₊ : ℝ) := by exact_mod_cast hpt
      exact hcast.trans (mul_le_mul_of_nonneg_left (Nat.floor_le ht) (by norm_num))
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hp0 : (0 : ℝ) < p := by linarith
    have hpm : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hN : (N : ℝ) = (16 / 7) * t ^ 2 := by
      calc
        (N : ℝ) = (16 / 7) * (Real.sqrt 7 ^ 2 / 16) * Real.sqrt N ^ 2 := by
          rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7), Real.sq_sqrt (Nat.cast_nonneg N)]
          ring
        _ = _ := by dsimp [t]; ring
    have hleading : (24 / 49) * t ≤
        (N : ℝ) / (2 * p) - (N : ℝ) ^ 2 / (8 * (p : ℝ) ^ 3) := by
      apply sub_nonneg.mp
      rw [hN, leading_score_sub _ _ hp0.ne']
      exact div_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hlo))
          (sub_nonneg.mpr hhi)) (by positivity)) (by positivity)
    have herror : (N : ℝ) ^ 2 / (8 * (p : ℝ) ^ 3 * ((p : ℝ) - 1)) ≤ 64 / 49 := by
      calc
        _ ≤ (N : ℝ) ^ 2 / (4 * (p : ℝ) ^ 4) := by
          apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          have hden : (p : ℝ) ≤ 2 * ((p : ℝ) - 1) := by linarith
          calc
            4 * (p : ℝ) ^ 4 = (4 * (p : ℝ) ^ 3) * p := by ring
            _ ≤ (4 * (p : ℝ) ^ 3) * (2 * ((p : ℝ) - 1)) :=
              mul_le_mul_of_nonneg_left hden (by positivity)
            _ = _ := by ring
        _ ≤ 64 / 49 := by
          apply (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (p : ℝ) ^ 4)).mpr
          have hpow := pow_le_pow_left₀ ht hlo 4
          rw [hN]
          nlinarith only [hpow]
    have hcompare :
        (N : ℝ) / (2 * p) - (N : ℝ) ^ 2 / (8 * (p : ℝ) ^ 3) -
            (N : ℝ) ^ 2 / (8 * (p : ℝ) ^ 3 * ((p : ℝ) - 1)) =
          (1 / (p : ℝ)) * ((N : ℝ) / 2 - (N : ℝ) ^ 2 / (8 * ((p : ℝ) * (p - 1)))) := by
      field_simp
      ring
    have hfinite :
        (1 / (p : ℝ)) * ((N : ℝ) / 2 - (N : ℝ) ^ 2 / (8 * ((p : ℝ) * (p - 1)))) ≤
          (1 / (p : ℝ)) * ((N : ℝ) / 2 - (N : ℝ) * (N - 1) / (8 * ((p : ℝ) * (p - 1)))) := by
      gcongr
      have hnonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      nlinarith only [hnonneg]
    calc
      _ ≤ (N : ℝ) / (2 * p) - (N : ℝ) ^ 2 / (8 * (p : ℝ) ^ 3) -
            (N : ℝ) ^ 2 / (8 * (p : ℝ) ^ 3 * ((p : ℝ) - 1)) :=
          sub_le_sub hleading herror
      _ ≤ (ell N : ℝ) := hcompare.le.trans (hfinite.trans (ell_ge_prime hp N))
  · refine le_trans ?_ (ErdosSwarm.Erdos530Real.ell_ge N)
    linarith [Real.sqrt_nonneg (N : ℝ)]

theorem three_tenths_le_bertrand_coefficient : (3 / 10 : ℝ) ≤ 6 * Real.sqrt 7 / 49 := by
  have hs : (49 / 20 : ℝ) ≤ Real.sqrt 7 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  linarith

end ErdosSwarm.Erdos530Mono

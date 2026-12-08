import ErdosSwarm.Erdos28DigitalMoments

/-!
# The first representation mean on multiples of powers of four

For the base-four digital basis, each fixed positive integer `q` gives an
exact count below `q * 4^(k+1)`. The mixed representations contribute twice
the cutoff. The two Cantor prefix totals scale by four per digit, while the
correction for the shared zero scales by two. The mean tends to `15/4` on
powers of four and to `4` on twice those powers, so it has no limit.
-/

namespace ErdosSwarm.Erdos28

open AdditiveCombinatorics Filter Finset
open scoped Topology

local notation "C" => radixCantor
local notation "D" => (fun x : ℕ => 2 * x) '' radixCantor
local notation "F(" q ")" => (∑ n ∈ range q, sumRep radixCantor n : ℕ)
local notation "S(" X ")" => (∑ n ∈ range X, sumRep digitalBasis n : ℕ)

private theorem prefixCount_double_radixCantor_two_mul (N : ℕ) :
    prefixCount D (2 * N) = prefixCount C N := by
  have hset : D ∩ Set.Iio (2 * N) = (fun x : ℕ => 2 * x) '' (C ∩ Set.Iio N) := by
    ext n
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hlt⟩
      change 2 * x < 2 * N at hlt
      exact ⟨x, ⟨hx, show x < N by omega⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hlt⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, Nat.mul_lt_mul_of_pos_left hlt (by decide)⟩
  rw [prefixCount, hset, Set.ncard_image_of_injective _ (fun x y h => by
    change 2 * x = 2 * y at h
    omega)]
  rfl

private theorem cantor_rep_total_mul_pow_four (q k : ℕ) :
    F(q * 4 ^ k) = 4 ^ k * F(q) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := sum_pow_sumRep_radixCantor_four_mul 1 (q * 4 ^ k) (by decide)
    simp only [pow_one] at h
    rw [show q * 4 ^ (k + 1) = 4 * (q * 4 ^ k) by ring, h, ih, pow_succ]
    ring

/-- With `F(q)` the Cantor representation total below `q`, the terms of
order `4^k` count pairs and the terms of order `2^k` correct for zero. -/
theorem sum_sumRep_digitalBasis_mul_pow_four_succ (q k : ℕ) (hq : 0 < q) :
    S(q * 4 ^ (k + 1)) + 2 ^ (k + 1) * (2 * prefixCount C q + prefixCount C (2 * q)) =
      4 ^ k * (4 * F(q) + F(2 * q) + 8 * q) + 1 := by
  have hcut : q * 4 ^ (k + 1) = 2 * ((2 * q) * 4 ^ k) := by ring
  have hD : prefixCount D (q * 4 ^ (k + 1)) = 2 ^ k * prefixCount C (2 * q) := by
    rw [hcut, prefixCount_double_radixCantor_two_mul]
    exact prefixCount_baseFourDigitsLT_mul_pow_four 2 (2 * q) k (by decide) (by decide)
  have hC : prefixCount C (q * 4 ^ (k + 1)) = 2 ^ (k + 1) * prefixCount C q :=
    prefixCount_baseFourDigitsLT_mul_pow_four 2 q (k + 1) (by decide) (by decide)
  have hDsum : (∑ n ∈ range (q * 4 ^ (k + 1)), sumRep D n) = 4 ^ k * F(2 * q) := by
    rw [hcut, sum_sumRep_double_radixCantor_two_mul, cantor_rep_total_mul_pow_four]
  have h := sum_sumRep_digitalBasis_add_shared_zero (q * 4 ^ (k + 1)) (by positivity)
  rw [hD, hC, hDsum, cantor_rep_total_mul_pow_four] at h
  convert h using 1 <;> ring

/-- For any fixed positive multiplier `q`, the mean has an explicit limit
determined by the Cantor representation totals below `q` and `2*q`. -/
theorem tendsto_mean_sumRep_digitalBasis_mul_pow_four (q : ℕ) (hq : 0 < q) :
    Tendsto (fun k : ℕ => (S(q * 4 ^ k) : ℝ) / (q * 4 ^ k : ℕ))
      atTop (𝓝 (((4 * F(q) + F(2 * q) + 8 * q : ℕ) : ℝ) / (4 * (q : ℝ)))) := by
  let t := 4 * F(q) + F(2 * q) + 8 * q
  let b := 2 * prefixCount C q + prefixCount C (2 * q)
  have hq₀ : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have h₂ := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2 / 4 : ℝ)) (by norm_num)
  have h₄ := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 4 : ℝ)) (by norm_num)
  have hlim : Tendsto (fun k : ℕ => (t : ℝ) / (4 * q) - (b : ℝ) / (2 * q) * (2 / 4 : ℝ) ^ k
      + 1 / (4 * q : ℝ) * (1 / 4 : ℝ) ^ k) atTop (𝓝 ((t : ℝ) / (4 * q))) := by
    simpa only [mul_zero, sub_zero, add_zero] using
      ((tendsto_const_nhds (x := (t : ℝ) / (4 * q))).sub (h₂.const_mul ((b : ℝ) / (2 * q)))).add
        (h₄.const_mul (1 / (4 * q : ℝ)))
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply hlim.congr
  intro k
  have h : (S(q * 4 ^ (k + 1)) : ℝ) + (2 : ℝ) ^ (k + 1) * b = (4 : ℝ) ^ k * t + 1 := by
    exact_mod_cast sum_sumRep_digitalBasis_mul_pow_four_succ q k hq
  rw [eq_sub_of_add_eq h]
  push_cast
  simp only [div_pow, one_pow, pow_succ]
  field_simp
  ring

/-- The mean on twice the powers of four tends to four. -/
theorem tendsto_mean_sumRep_digitalBasis_two_mul_pow_four :
    Tendsto (fun k : ℕ => (S(2 * 4 ^ k) : ℝ) / (2 * 4 ^ k : ℕ)) atTop (𝓝 4) := by
  have h₂ : F(2) = 3 := sum_sumRep_radixCantor_two_mul_pow_four 0
  have h₄ : F(4) = 4 := by
    simpa only [pow_one] using sum_pow_sumRep_radixCantor_pow_four 1 1 (by decide)
  have hphase : (((4 * F(2) + F(2 * 2) + 8 * 2 : ℕ) : ℝ) / (4 * (2 : ℝ))) = 4 := by
    rw [h₂, show 2 * 2 = 4 by decide, h₄]
    norm_num
  simpa only [Nat.cast_ofNat, hphase] using tendsto_mean_sumRep_digitalBasis_mul_pow_four 2 (by decide)

/-- The natural-cutoff means have two distinct subsequential limits. -/
theorem not_tendsto_mean_sumRep_digitalBasis (L : ℝ) :
    ¬ Tendsto (fun X : ℕ => (S(X) : ℝ) / X) atTop (𝓝 L) := by
  intro h
  have hpow := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (4 : ℕ))
  have htwo : Tendsto (fun k : ℕ => 2 * 4 ^ k) atTop atTop :=
    tendsto_atTop_mono (f := fun k : ℕ => 4 ^ k) (fun k => by omega) hpow
  have h₁ : Tendsto (fun k : ℕ => (S(4 ^ k) : ℝ) / (4 : ℝ) ^ k) atTop (𝓝 L) := by
    simpa only [Function.comp_def, Nat.cast_pow, Nat.cast_ofNat] using h.comp hpow
  have he₁ := tendsto_nhds_unique h₁ tendsto_mean_sumRep_digitalBasis_pow_four
  have he₂ := tendsto_nhds_unique (h.comp htwo) tendsto_mean_sumRep_digitalBasis_two_mul_pow_four
  linarith

end ErdosSwarm.Erdos28

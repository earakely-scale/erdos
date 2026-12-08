import ErdosSwarm

/-! Root-import checks for the first mean along integer multiples of powers of four. -/

open AdditiveCombinatorics ErdosSwarm.Erdos28 Filter Finset
open scoped Topology

local notation "F(" q ")" => (∑ n ∈ range q, sumRep radixCantor n : ℕ)
local notation "S(" X ")" => (∑ n ∈ range X, sumRep digitalBasis n : ℕ)

example (q k : ℕ) (hq : 0 < q) :
    S(q * 4 ^ (k + 1)) + 2 ^ (k + 1) *
      (2 * prefixCount radixCantor q + prefixCount radixCantor (2 * q)) =
        4 ^ k * (4 * F(q) + F(2 * q) + 8 * q) + 1 :=
  sum_sumRep_digitalBasis_mul_pow_four_succ q k hq

example (q : ℕ) (hq : 0 < q) :
    Tendsto (fun k : ℕ => (S(q * 4 ^ k) : ℝ) / (q * 4 ^ k : ℕ))
      atTop (𝓝 (((4 * F(q) + F(2 * q) + 8 * q : ℕ) : ℝ) / (4 * (q : ℝ)))) :=
  tendsto_mean_sumRep_digitalBasis_mul_pow_four q hq

example : Tendsto (fun k : ℕ => (S(4 ^ k) : ℝ) / (4 : ℝ) ^ k) atTop (𝓝 (15 / 4)) := by
  have h₁ : F(1) = 1 := by
    simpa only [pow_zero, pow_one] using sum_pow_sumRep_radixCantor_pow_four 1 0 (by decide)
  have h₂ : F(2) = 3 := sum_sumRep_radixCantor_two_mul_pow_four 0
  have hphase : (((4 * F(1) + F(2 * 1) + 8 * 1 : ℕ) : ℝ) / (4 * (1 : ℝ))) = 15 / 4 := by
    rw [h₁, mul_one, h₂]
    norm_num
  rw [← hphase]
  simpa only [one_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
    tendsto_mean_sumRep_digitalBasis_mul_pow_four 1 (by decide)

example : Tendsto (fun k : ℕ => (S(2 * 4 ^ k) : ℝ) / (2 * 4 ^ k : ℕ)) atTop (𝓝 4) :=
  tendsto_mean_sumRep_digitalBasis_two_mul_pow_four

example : Tendsto (fun k : ℕ => (S(3 * 4 ^ k) : ℝ) / (3 * 4 ^ k : ℕ)) atTop (𝓝 (25 / 6)) := by
  have h₃ : F(3) = 4 := by
    norm_num [sum_range_succ, sumRep_radixCantor_eq_digits, -sumRep_def]
  have h₆ : F(6) = 10 := by
    norm_num [sum_range_succ, sumRep_radixCantor_eq_digits, -sumRep_def]
  have hphase : (((4 * F(3) + F(2 * 3) + 8 * 3 : ℕ) : ℝ) / (4 * (3 : ℝ))) = 25 / 6 := by
    rw [h₃, show 2 * 3 = 6 by decide, h₆]
    norm_num
  simpa only [Nat.cast_ofNat, hphase] using tendsto_mean_sumRep_digitalBasis_mul_pow_four 3 (by decide)

example : S(8) = 21 := by
  have hI : Set.Iio (2 : ℕ) ⊆ radixCantor := by
    intro n hn
    change n < 2 at hn
    interval_cases n <;> norm_num [radixCantor, baseFourDigitsLT]
  have hP₂ : prefixCount radixCantor 2 = 2 := by
    rw [prefixCount, Set.inter_eq_right.mpr hI, Nat.ncard_Iio]
  have hP₄ : prefixCount radixCantor 4 = 2 := prefixCount_radixCantor_pow_four 1
  have hF₂ : F(2) = 3 := sum_sumRep_radixCantor_two_mul_pow_four 0
  have hF₄ : F(4) = 4 := by
    simpa only [pow_one] using sum_pow_sumRep_radixCantor_pow_four 1 1 (by decide)
  have h := sum_sumRep_digitalBasis_mul_pow_four_succ 2 0 (by decide)
  change S(8) + 2 * (2 * prefixCount radixCantor 2 + prefixCount radixCantor 4) =
    1 * (4 * F(2) + F(4) + 8 * 2) + 1 at h
  rw [hP₂, hP₄, hF₂, hF₄] at h
  omega

example (L : ℝ) : ¬ Tendsto (fun X : ℕ => (S(X) : ℝ) / X) atTop (𝓝 L) :=
  not_tendsto_mean_sumRep_digitalBasis L

#print axioms prefixCount_baseFourDigitsLT_mul_pow_four
#print axioms sum_sumRep_digitalBasis_add_shared_zero
#print axioms sum_sumRep_double_radixCantor_two_mul
#print axioms sum_sumRep_digitalBasis_mul_pow_four_succ
#print axioms tendsto_mean_sumRep_digitalBasis_mul_pow_four
#print axioms tendsto_mean_sumRep_digitalBasis_two_mul_pow_four
#print axioms not_tendsto_mean_sumRep_digitalBasis

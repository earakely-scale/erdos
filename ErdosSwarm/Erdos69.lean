import FormalConjectures.ErdosProblems.«69»

/-!
# Binary tails for Erdős problem 69

A rational binary series with integer coefficients has a single denominator
that clears every rescaled tail. For composite dilations, prime factors shared
with the shifted argument give an explicit correction.
-/

namespace ErdosSwarm.Erdos69

open scoped ArithmeticFunction.omega

/-- The binary series from Erdős problem 69, including its two zero terms. -/
noncomputable def omegaSeries : ℝ := ∑' n : ℕ, (ω n : ℝ) / 2 ^ n

/-- The tail starting at index `n`, multiplied by `2 ^ n`. -/
noncomputable def binaryTail (a : ℕ → ℤ) (n : ℕ) : ℝ :=
  ∑' k : ℕ, (a (k + n) : ℝ) / 2 ^ k

private theorem binaryTail_eq (a : ℕ → ℤ)
    (ha : Summable fun n : ℕ ↦ (a n : ℝ) / 2 ^ n) (n : ℕ) :
    binaryTail a n = 2 ^ n * (∑' k : ℕ, (a k : ℝ) / 2 ^ k) -
      (∑ k ∈ Finset.range n, (a k : ℝ) * 2 ^ (n - k)) := by
  have hterm (k : ℕ) :
      (a (k + n) : ℝ) / 2 ^ k = 2 ^ n * ((a (k + n) : ℝ) / 2 ^ (k + n)) := by
    rw [pow_add]
    field_simp
  have hprefix : (∑ k ∈ Finset.range n, (a k : ℝ) * 2 ^ (n - k)) =
      2 ^ n * (∑ k ∈ Finset.range n, (a k : ℝ) / 2 ^ k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : k ≤ n := (Finset.mem_range.mp hk).le
    conv_rhs => rw [← Nat.sub_add_cancel hkn, pow_add]
    field_simp
  rw [binaryTail, tsum_congr hterm, tsum_mul_left, hprefix, ← ha.sum_add_tsum_nat_add n]
  ring

/-- A rational binary series gives a nonzero common denominator for all rescaled tails. -/
theorem exists_common_denominator (a : ℕ → ℤ)
    (ha : Summable fun n : ℕ ↦ (a n : ℝ) / 2 ^ n)
    (h : ¬ Irrational (∑' n : ℕ, (a n : ℝ) / 2 ^ n)) :
    ∃ q : ℕ, 0 < q ∧ ∀ n : ℕ, ∃ z : ℤ, (q : ℝ) * binaryTail a n = z := by
  obtain ⟨r, hr⟩ := exists_rat_of_not_irrational h
  have hden : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  have hmul : (r.den : ℝ) * (r : ℝ) = r.num := by
    rw [Rat.cast_def]
    field_simp
  refine ⟨r.den, r.den_pos, fun n ↦ ⟨
    (2 : ℤ) ^ n * r.num - (r.den : ℤ) * ∑ k ∈ Finset.range n, a k * 2 ^ (n - k), ?_⟩⟩
  rw [binaryTail_eq a ha, hr]
  push_cast
  linear_combination (2 : ℝ) ^ n * hmul

/-- Overlapping prime factors are the correction to additivity under multiplication. -/
theorem omega_mul_add_overlap {a n : ℕ} (ha : a ≠ 0) (hn : n ≠ 0) :
    ω (a * n) + (a.primeFactors ∩ n.primeFactors).card = ω a + ω n := by
  have hcard (m : ℕ) : ω m = m.primeFactors.card := by
    rw [ArithmeticFunction.cardDistinctFactors_apply, ← List.card_toFinset, Nat.toFinset_factors]
  simp only [hcard, Nat.primeFactors_mul ha hn]
  exact Finset.card_union_add_card_inter _ _

/-- The rescaled additive correction for multiples of `a`. -/
noncomputable def overlapTail (a n : ℕ) : ℝ :=
  ∑' k : ℕ, ((a.primeFactors ∩ (k + n).primeFactors).card : ℝ) / 2 ^ k

theorem summable_div_two_pow (c : ℝ) : Summable fun k : ℕ ↦ c / 2 ^ k := by
  have hg : Summable fun k : ℕ ↦ (1 / 2 : ℝ) ^ k :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  simpa [div_pow, div_eq_mul_inv] using hg.mul_left c

theorem tsum_div_two_pow (c : ℝ) : (∑' k : ℕ, c / 2 ^ k) = 2 * c := by
  simp_rw [show ∀ k : ℕ, c / 2 ^ k = c * (1 / 2 : ℝ) ^ k by
    intro k
    rw [div_pow, one_pow, div_eq_mul_inv, one_div]]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num [div_eq_mul_inv, mul_comm]

private theorem summable_weighted_omega_shift (n : ℕ) :
    Summable fun k : ℕ ↦ (ω (k + n) : ℝ) / 2 ^ k := by
  have hshift := (summable_nat_add_iff n).mpr
    ArithmeticFunction.summable_cardDistinctFactors_div_two_pow
  have hscaled (k : ℕ) :
      (ω (k + n) : ℝ) / 2 ^ k = (2 : ℝ) ^ n * ((ω (k + n) : ℝ) / 2 ^ (k + n)) := by
    rw [pow_add]
    field_simp
  simp_rw [hscaled]
  exact hshift.mul_left ((2 : ℝ) ^ n)

private theorem weighted_dilation_add_overlap {a n : ℕ} (ha : a ≠ 0) (hn : n ≠ 0) (k : ℕ) :
    (ω (a * (k + n)) : ℝ) / 2 ^ k +
        ((a.primeFactors ∩ (k + n).primeFactors).card : ℝ) / 2 ^ k =
      (ω a : ℝ) / 2 ^ k + (ω (k + n) : ℝ) / 2 ^ k := by
  rw [← add_div, ← add_div]
  congr 1
  exact_mod_cast omega_mul_add_overlap ha (show k + n ≠ 0 by omega)

theorem summable_weighted_omega_dilation {a n : ℕ} (ha : a ≠ 0) (hn : n ≠ 0) :
    Summable fun k : ℕ ↦ (ω (a * (k + n)) : ℝ) / 2 ^ k :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ by
    rw [← weighted_dilation_add_overlap ha hn k]
    exact le_add_of_nonneg_right (by positivity))
    ((summable_div_two_pow (ω a : ℝ)).add (summable_weighted_omega_shift n))

/-- With the overlap correction, dilation adds the integer `2 * ω a` to a tail. -/
theorem dilated_binaryTail_add_overlap {a n : ℕ} (ha : a ≠ 0) (hn : n ≠ 0) :
    binaryTail (fun k ↦ (ω (a * k) : ℤ)) n + overlapTail a n =
      2 * (ω a : ℝ) + binaryTail (fun k ↦ (ω k : ℤ)) n := by
  have hconst := summable_div_two_pow (ω a : ℝ)
  have hω := summable_weighted_omega_shift n
  have hover : Summable fun k : ℕ ↦ ((a.primeFactors ∩ (k + n).primeFactors).card : ℝ) / 2 ^ k :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ by
      rw [← weighted_dilation_add_overlap ha hn k]
      exact le_add_of_nonneg_left (by positivity)) (hconst.add hω)
  simp only [binaryTail, overlapTail, Int.cast_natCast]
  rw [← (summable_weighted_omega_dilation ha hn).tsum_add hover, ← tsum_div_two_pow (ω a : ℝ),
    ← hconst.tsum_add hω]
  exact tsum_congr (weighted_dilation_add_overlap ha hn)

/-- A common denominator also clears the corrected dilated tails. -/
theorem corrected_dilated_binaryTail_integral {q a n : ℕ}
    (htail : ∀ m : ℕ, ∃ z : ℤ, (q : ℝ) * binaryTail (fun k ↦ (ω k : ℤ)) m = z)
    (ha : a ≠ 0) (hn : n ≠ 0) :
    ∃ z : ℤ, (q : ℝ) *
      (binaryTail (fun k ↦ (ω (a * k) : ℤ)) n + overlapTail a n) = z := by
  obtain ⟨z, hz⟩ := htail n
  refine ⟨(q : ℤ) * (2 * (ω a : ℤ)) + z, ?_⟩
  rw [dilated_binaryTail_add_overlap ha hn, mul_add, hz]
  push_cast
  ring

theorem omegaSeries_eq_shifted :
    omegaSeries = ∑' n : ℕ, (ω (n + 2) : ℝ) / 2 ^ (n + 2) := by
  rw [omegaSeries, ← ArithmeticFunction.summable_cardDistinctFactors_div_two_pow.sum_add_tsum_nat_add 2]
  simp [Finset.sum_range_succ]

end ErdosSwarm.Erdos69

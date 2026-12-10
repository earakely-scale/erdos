import ErdosSwarm.Erdos28DigitNoCarry
import ErdosSwarm.Erdos28DigitSumset

/-!
# Logarithmic representation counts on the support of a digit sumset

For a radix alphabet with no carries, a represented target of length `k`
has `k` digits in `D + D`, including leading zeros. Its ordered representation
count is the product of the single-digit counts. Under uniform counting on
these targets, both the mean and the variance of the logarithm are therefore
`k` times their single-digit values. Chebyshev's inequality bounds the fraction
of represented targets whose average digit logarithm differs from its mean.
-/

namespace ErdosSwarm.Erdos28Windows

open AdditiveCombinatorics Finset
open scoped Pointwise

/-- Mean log representation count for a uniformly chosen represented digit. -/
noncomputable def digitSumLogMean (D : Finset ℕ) : ℝ :=
  (∑ r ∈ D + D, Real.log (sumRep (D : Set ℕ) r)) / (D + D).card

/-- Variance of the log representation count on the represented digits. -/
noncomputable def digitSumLogVariance (D : Finset ℕ) : ℝ :=
  (∑ r ∈ D + D, (Real.log (sumRep (D : Set ℕ) r) - digitSumLogMean D) ^ 2) / (D + D).card

private theorem sum_digitBlock_append {q : ℕ} {T : Finset ℕ} (hq : 0 < q)
    (hT : T ⊆ range q) (k : ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ digitBlock q T (k + 1), f n =
      ∑ t ∈ digitBlock q T k, ∑ r ∈ T, f (q * t + r) := by
  rw [digitBlock, image₂, sum_image, sum_product]
  · rfl
  rintro ⟨a, r⟩ har ⟨b, s⟩ hbs h
  have hr := mem_range.mp (hT (mem_product.mp har).2)
  have hs := mem_range.mp (hT (mem_product.mp hbs).2)
  change q * a + r = q * b + s at h
  exact Prod.ext
    (by simpa [Nat.mul_add_div hq, Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hs] using
      congrArg (· / q) h)
    (by simpa [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hs] using congrArg (· % q) h)

private theorem centered_log_digitBlock_moments {q : ℕ} {D : Finset ℕ} (hq : 1 < q)
    (hD : D ⊆ range q) (h0 : 0 ∈ D) (hnc : ∀ a ∈ D, ∀ b ∈ D, a + b < q) (k : ℕ) :
    (∑ n ∈ digitBlock q (D + D) k,
        (Real.log (sumRep (digitFamily q D) n) - k * digitSumLogMean D)) = 0 ∧
    (∑ n ∈ digitBlock q (D + D) k,
        (Real.log (sumRep (digitFamily q D) n) - k * digitSumLogMean D) ^ 2) =
      ((D + D).card : ℝ) ^ k * k * digitSumLogVariance D := by
  let T := D + D
  let m : ℝ := T.card
  let μ := digitSumLogMean D
  let w (r : ℕ) := Real.log (sumRep (D : Set ℕ) r) - μ
  let z (j n : ℕ) := Real.log (sumRep (digitFamily q D) n) - j * μ
  have hT : T ⊆ range q := by simpa only [T, add_subset_iff, mem_range] using hnc
  have hzero : 0 ∈ T := by simpa only [T, add_zero] using add_mem_add h0 h0
  have hm : m ≠ 0 := Nat.cast_ne_zero.mpr (card_ne_zero.mpr ⟨0, hzero⟩)
  have hw : ∑ r ∈ T, w r = 0 := by
    simp only [w, μ, digitSumLogMean, sum_sub_distrib, sum_const, nsmul_eq_mul]
    change _ - m * (_ / m) = 0
    field_simp
    exact sub_self _
  have hv : ∑ r ∈ T, (w r) ^ 2 = m * digitSumLogVariance D := by
    change _ = m * (_ / m)
    field_simp
    rfl
  have step (j : ℕ) (F : ℝ → ℝ) :
      ∑ n ∈ digitBlock q T (j + 1), F (z (j + 1) n) =
        ∑ t ∈ digitBlock q T j, ∑ r ∈ T, F (z j t + w r) := by
    rw [sum_digitBlock_append (by omega) hT]
    refine sum_congr rfl fun t ht => sum_congr rfl fun r hr => congrArg F ?_
    have hr' : r ∈ (D : Set ℕ) + D := by
      rw [← coe_add]
      exact hr
    have ht' : t ∈ digitFamily q D + digitFamily q D := by
      rw [digitFamily_add_self_eq_digitFamily q h0]
      exact Set.mem_iUnion.mpr ⟨j, ht⟩
    have hrd := (Erdos28.sumRep_eq_zero_iff_not_mem_add _ _).not.mpr (not_not.mpr hr')
    have htd := (Erdos28.sumRep_eq_zero_iff_not_mem_add _ _).not.mpr (not_not.mpr ht')
    simp only [z, w, add_comm (q * t) r, sumRep_digitFamily_add_mul_of_noCarry hq hD h0 hnc
      (mem_range.mp (hT hr)), Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr hrd)
      (Nat.cast_ne_zero.mpr htd), Nat.cast_add, Nat.cast_one]
    ring
  change (∑ n ∈ digitBlock q T k, z k n) = 0 ∧
    (∑ n ∈ digitBlock q T k, (z k n) ^ 2) = m ^ k * k * digitSumLogVariance D
  induction k with
  | zero =>
    have hR := sumRep_digitFamily_eq_prod_digits hq hD h0 hnc 0
    simp only [Nat.digits_zero, List.map_nil, List.prod_nil] at hR
    simp [digitBlock, z, hR, -sumRep_def]
  | succ k ih =>
    constructor
    · rw [step k (fun x => x)]
      simp only [sum_add_distrib, sum_const, nsmul_eq_mul, hw, add_zero, ← mul_sum, ih.1,
        mul_zero]
    · rw [step k (fun x => x ^ 2)]
      simp only [add_sq, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, hw, mul_zero,
        add_zero, ih.2, hv, card_digitBlock hT, Nat.cast_pow, Nat.cast_succ]
      rw [pow_succ m]
      dsimp only [m]
      ring

/-- Total logarithm of the ordered representation counts over all represented targets below
`q ^ k`. Leading zeros contribute a digit logarithm of zero. -/
theorem sum_log_sumRep_digitBlock_support {q : ℕ} {D : Finset ℕ} (hq : 1 < q)
    (hD : D ⊆ range q) (h0 : 0 ∈ D) (hnc : ∀ a ∈ D, ∀ b ∈ D, a + b < q) (k : ℕ) :
    ∑ n ∈ digitBlock q (D + D) k, Real.log (sumRep (digitFamily q D) n) =
      ((D + D).card : ℝ) ^ k * k * digitSumLogMean D := by
  have h := (centered_log_digitBlock_moments hq hD h0 hnc k).1
  have hT : D + D ⊆ range q := by simpa only [add_subset_iff, mem_range] using hnc
  rw [sum_sub_distrib, sub_eq_zero] at h
  simpa only [sum_const, nsmul_eq_mul, card_digitBlock hT, Nat.cast_pow, mul_assoc] using h

/-- Total squared deviation of the log representation count from its block mean on the support. -/
theorem sum_sq_log_sumRep_digitBlock_support {q : ℕ} {D : Finset ℕ} (hq : 1 < q)
    (hD : D ⊆ range q) (h0 : 0 ∈ D) (hnc : ∀ a ∈ D, ∀ b ∈ D, a + b < q) (k : ℕ) :
    ∑ n ∈ digitBlock q (D + D) k,
        (Real.log (sumRep (digitFamily q D) n) - k * digitSumLogMean D) ^ 2 =
      ((D + D).card : ℝ) ^ k * k * digitSumLogVariance D :=
  (centered_log_digitBlock_moments hq hD h0 hnc k).2

/-- Fraction of represented targets with a specified deviation from the block mean. -/
theorem card_log_sumRep_digitBlock_deviation_le {q k : ℕ} {D : Finset ℕ} {ε : ℝ}
    (hq : 1 < q) (hD : D ⊆ range q) (h0 : 0 ∈ D) (hnc : ∀ a ∈ D, ∀ b ∈ D, a + b < q)
    (hk : 0 < k) (hε : 0 < ε) :
    (((digitBlock q (D + D) k).filter fun n =>
      (k : ℝ) * ε ≤ |Real.log (sumRep (digitFamily q D) n) - k * digitSumLogMean D|).card : ℝ) /
      ((D + D).card : ℝ) ^ k ≤ digitSumLogVariance D / (k * ε ^ 2) := by
  classical
  let B := digitBlock q (D + D) k
  let z (n : ℕ) := Real.log (sumRep (digitFamily q D) n) - k * digitSumLogMean D
  let E := B.filter fun n => (k : ℝ) * ε ≤ |z n|
  let m : ℝ := (D + D).card
  have hm : 0 < m := Nat.cast_pos.mpr (card_pos.mpr ⟨0, by simpa using add_mem_add h0 h0⟩)
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hcount : (E.card : ℝ) * (k * ε) ^ 2 ≤ m ^ k * k * digitSumLogVariance D := calc
    (E.card : ℝ) * (k * ε) ^ 2 = ∑ _n ∈ E, (k * ε) ^ 2 := by simp
    _ ≤ ∑ n ∈ E, (z n) ^ 2 := sum_le_sum fun n hn => by
      simpa only [sq_abs] using
        pow_le_pow_left₀ (by positivity : 0 ≤ (k : ℝ) * ε) (mem_filter.mp hn).2 2
    _ ≤ ∑ n ∈ B, (z n) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun n _ _ => sq_nonneg (z n)
    _ = _ := sum_sq_log_sumRep_digitBlock_support hq hD h0 hnc k
  change (E.card : ℝ) / m ^ k ≤ digitSumLogVariance D / (k * ε ^ 2)
  apply (div_le_div_iff₀ (pow_pos hm _) (by positivity)).mpr
  apply (mul_le_mul_iff_left₀ hk').mp
  calc
    _ = (E.card : ℝ) * (k * ε) ^ 2 := by ring
    _ ≤ _ := hcount
    _ = _ := by ring

end ErdosSwarm.Erdos28Windows

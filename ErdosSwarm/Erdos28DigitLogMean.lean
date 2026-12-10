import ErdosSwarm.Erdos28DigitDensity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# A lower bound for representation growth from the ordinary digit counts

Let every digit below `q` be a sum of two members of `D`, write `d(r)` for
its ordered representation count, and let `R(n)` count representations of
`n` by the infinite digit family. For `s > 0`, the sum of the negative
moments over a block is at most `(∑ r < q, d(r)^(-s))^k`. Each ordinary
digit representation extends each representation of the upper digits, and
any additional representations decrease the negative moment.

Consequently, the targets with `R(n) ≤ n^α` have density zero whenever
`0 ≤ α` and `α * q * log q < ∑ r < q, log d(r)`. The finite bound counts
these targets below `q^k` for every positive choice of `s`.
-/

namespace ErdosSwarm.Erdos28Windows

open AdditiveCombinatorics Finset Filter
open scoped Topology

/-- The negative moment of the block counts is bounded by the product of the
single-digit negative moments. -/
theorem sum_neg_rpow_sumRep_digitBlock_le {q : ℕ} {D : Finset ℕ} {s : ℝ}
    (hq : 1 < q) (hD : D ⊆ range q)
    (hcover : ∀ r < q, ∃ a ∈ D, ∃ b ∈ D, a + b = r) (hs : 0 < s) (k : ℕ) :
    ∑ n ∈ range (q ^ k), (sumRep (digitBlock q D k : Set ℕ) n : ℝ) ^ (-s) ≤
      (∑ r ∈ range q, (sumRep (D : Set ℕ) r : ℝ) ^ (-s)) ^ k := by
  let d (r : ℕ) : ℝ := sumRep (D : Set ℕ) r
  let R (k n : ℕ) : ℝ := sumRep (digitBlock q D k : Set ℕ) n
  change ∑ n ∈ range (q ^ k), R k n ^ (-s) ≤ (∑ r ∈ range q, d r ^ (-s)) ^ k
  induction k with
  | zero => simp [R, digitBlock, sumRep_def, filter_singleton]
  | succ k ih =>
    have hstep (t : ℕ) (ht : t < q ^ k) (r : ℕ) (hr : r < q) :
        R (k + 1) (r + q * t) ^ (-s) ≤ R k t ^ (-s) * d r ^ (-s) := by
      have hd : 0 < d r := Nat.cast_pos.mpr (one_le_sumRep_digit hcover hr)
      have hR : 0 < R k t := Nat.cast_pos.mpr (one_le_sumRep_digitBlock (by omega) hcover ht)
      have hprod : d r * R k t ≤ R (k + 1) (r + q * t) := by
        dsimp only [d, R]
        exact_mod_cast mul_sumRep_le_sumRep_digitBlock_succ hD k t r
      rw [mul_comm (R k t ^ (-s)), ← Real.mul_rpow hd.le hR.le]
      exact Real.rpow_le_rpow_of_nonpos (mul_pos hd hR) hprod (neg_nonpos.mpr hs.le)
    rw [pow_succ q, sum_range_mul_radix, pow_succ]
    calc
      _ ≤ ∑ t ∈ range (q ^ k), ∑ r ∈ range q, R k t ^ (-s) * d r ^ (-s) :=
        sum_le_sum fun t ht => sum_le_sum fun r hr => hstep t (mem_range.mp ht) r (mem_range.mp hr)
      _ = (∑ t ∈ range (q ^ k), R k t ^ (-s)) * ∑ r ∈ range q, d r ^ (-s) := by
        simp_rw [← mul_sum, ← sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right ih (sum_nonneg fun r _ => Real.rpow_nonneg
        (Nat.cast_nonneg _) _)

/-- Count targets below `q^k` whose ordered representation count in the infinite
family is at most the given power of the target. -/
theorem ncard_sumRep_digitFamily_le_rpow_of_digit_counts {q : ℕ} {D : Finset ℕ} {α s : ℝ}
    (hq : 1 < q) (hD : D ⊆ range q)
    (hcover : ∀ r < q, ∃ a ∈ D, ∃ b ∈ D, a + b = r) (hα : 0 ≤ α) (hs : 0 < s) (k : ℕ) :
    (({n : ℕ | (sumRep (digitFamily q D) n : ℝ) ≤ (n : ℝ) ^ α} ∩ Set.Iio (q ^ k)).ncard : ℝ) ≤
      ((q : ℝ) ^ (s * α) * ∑ r ∈ range q, (sumRep (D : Set ℕ) r : ℝ) ^ (-s)) ^ k := by
  classical
  let E := (range (q ^ k)).filter fun n => (sumRep (digitFamily q D) n : ℝ) ≤ (n : ℝ) ^ α
  let R (n : ℕ) : ℝ := sumRep (digitBlock q D k : Set ℕ) n
  let U : ℝ := ((q : ℝ) ^ (s * α)) ^ k
  have hqR : 0 ≤ (q : ℝ) := Nat.cast_nonneg _
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hset : {n : ℕ | (sumRep (digitFamily q D) n : ℝ) ≤ (n : ℝ) ^ α} ∩ Set.Iio (q ^ k) =
      (E : Set ℕ) := by
    ext n
    simp [E, and_comm]
  have hpoint (n : ℕ) (hn : n ∈ E) : 1 ≤ U * R n ^ (-s) := by
    obtain ⟨hnt, hcap⟩ := mem_filter.mp hn
    have hlt := mem_range.mp hnt
    have hR : 0 < R n := Nat.cast_pos.mpr (one_le_sumRep_digitBlock (by omega) hcover hlt)
    have hsub : R n ≤ (sumRep (digitFamily q D) n : ℝ) := by
      exact Nat.cast_le.mpr (sumRep_mono_set (Set.subset_iUnion (fun i => (digitBlock q D i : Set ℕ)) k) n)
    rw [Real.rpow_neg hR.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hR _)]
    calc
      R n ^ s ≤ ((n : ℝ) ^ α) ^ s := Real.rpow_le_rpow hR.le (hsub.trans hcap) hs.le
      _ = (n : ℝ) ^ (s * α) := by rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_comm α]
      _ ≤ ((q : ℝ) ^ k) ^ (s * α) := Real.rpow_le_rpow (Nat.cast_nonneg _)
        (by exact_mod_cast hlt.le) (mul_nonneg hs.le hα)
      _ = U := (Real.rpow_pow_comm hqR _ k).symm
  rw [hset, Set.ncard_coe_finset, mul_pow]
  calc
    (E.card : ℝ) = ∑ _n ∈ E, (1 : ℝ) := by simp
    _ ≤ ∑ n ∈ E, U * R n ^ (-s) := sum_le_sum hpoint
    _ ≤ ∑ n ∈ range (q ^ k), U * R n ^ (-s) := sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) fun n _ _ => mul_nonneg hU (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ = U * ∑ n ∈ range (q ^ k), R n ^ (-s) := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_neg_rpow_sumRep_digitBlock_le hq hD hcover hs k) hU

/-- A strict gap between the requested exponent and the mean digit logarithm
makes the finite counting bound smaller than `q^k` by a geometric factor. -/
private theorem exists_digit_tilt_lt {q : ℕ} {α : ℝ} {d : ℕ → ℝ} (hq : 0 < q)
    (hd : ∀ r < q, 0 < d r)
    (hgap : α * q * Real.log q < ∑ r ∈ range q, Real.log (d r)) :
    ∃ s : ℝ, 0 < s ∧ (q : ℝ) ^ (s * α) * ∑ r ∈ range q, d r ^ (-s) < q := by
  let f (s : ℝ) := (q : ℝ) ^ (s * α) * ∑ r ∈ range q, d r ^ (-s)
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hfactor : HasDerivAt (fun s : ℝ => (q : ℝ) ^ (s * α)) (Real.log q * α) 0 := by
    simpa using HasDerivAt.const_rpow hqR ((hasDerivAt_id (0 : ℝ)).mul_const α)
  have hsum : HasDerivAt (fun s : ℝ => ∑ r ∈ range q, d r ^ (-s))
      (∑ r ∈ range q, -Real.log (d r)) 0 := by
    apply HasDerivAt.fun_sum
    intro r hr
    simpa using HasDerivAt.const_rpow (hd r (mem_range.mp hr)) (hasDerivAt_id (0 : ℝ)).neg
  have hf : HasDerivAt f (Real.log q * α * q - ∑ r ∈ range q, Real.log (d r)) 0 := by
    simpa [f, Pi.mul_def, sub_eq_add_neg] using hfactor.mul hsum
  have hneg : Real.log q * α * q - ∑ r ∈ range q, Real.log (d r) < 0 := by linarith
  have hsec := hf.tendsto_slope_zero_right.eventually_lt_const hneg
  have hpos : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  obtain ⟨s, hs, hlt⟩ := (Filter.Eventually.and hpos hsec).exists
  have hdec : f s < f 0 := by
    have hmul : s⁻¹ * (f s - f 0) < 0 := by simpa using hlt
    by_contra h
    exact hmul.not_ge (mul_nonneg (inv_pos.mpr hs).le (sub_nonneg.mpr (not_lt.mp h)))
  exact ⟨s, hs, by simpa [f] using hdec⟩

/-- Below the mean of the digit logarithms divided by `log q`, the targets with
at most `n^α` ordered representations have natural density zero. -/
theorem hasDensity_zero_sumRep_digitFamily_le_rpow_of_log_mean {q : ℕ} {D : Finset ℕ} {α : ℝ}
    (hq : 1 < q) (hD : D ⊆ range q)
    (hcover : ∀ r < q, ∃ a ∈ D, ∃ b ∈ D, a + b = r) (hα : 0 ≤ α)
    (hgap : α * q * Real.log q < ∑ r ∈ range q, Real.log (sumRep (D : Set ℕ) r)) :
    {n : ℕ | (sumRep (digitFamily q D) n : ℝ) ≤ (n : ℝ) ^ α}.HasDensity 0 := by
  obtain ⟨s, hs, hlt⟩ := exists_digit_tilt_lt (by omega : 0 < q)
    (d := fun r => (sumRep (D : Set ℕ) r : ℝ))
    (fun r hr => by exact_mod_cast one_le_sumRep_digit hcover hr) hgap
  let B := (q : ℝ) ^ (s * α) * ∑ r ∈ range q, (sumRep (D : Set ℕ) r : ℝ) ^ (-s)
  have hqR : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine hasDensity_zero_of_radix_bound hq (C := 1) (ρ := B / q) zero_le_one
    (div_nonneg hB hqR.le) ((div_lt_one hqR).mpr hlt) fun k => ?_
  have hcancel : (q : ℝ) * (B / q) = B := by field_simp
  rw [one_mul, hcancel]
  exact ncard_sumRep_digitFamily_le_rpow_of_digit_counts hq hD hcover hα hs k

end ErdosSwarm.Erdos28Windows

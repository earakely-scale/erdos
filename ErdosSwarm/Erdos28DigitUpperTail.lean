import ErdosSwarm.Erdos28DigitNoCarry
import ErdosSwarm.Erdos28DigitLogMean

/-!
# The typical representation exponent for digit sums without carries

For a radix `q` and digit alphabet `D`, let `d(r)` count the ordered digit pairs
with sum `r` and `R(n)` count the ordered representations by the digit family.
Without carries, the exact digit product gives a real-moment identity on each
radix block, including for alphabets with missing digit sums.

When all digits are represented, a positive moment bounds the number of targets
with `R(n) ≥ n^α` on each interval `[q^k, q^(k+1))`. These targets have density zero
whenever `α` exceeds the mean of `log d(r)` divided by `log q`. The lower-tail
theorem in `Erdos28DigitLogMean` gives the other side of this exponent.
-/

namespace ErdosSwarm.Erdos28Windows

open AdditiveCombinatorics Finset

/-- Real powers of the representation count factor over a full radix block.
This gives all positive moments, even when some digit sums are missing. -/
theorem sum_range_sumRep_digitFamily_rpow_of_noCarry {q : ℕ} {D : Finset ℕ} (hq : 1 < q)
    (hD : D ⊆ range q) (h0 : 0 ∈ D) (hnc : ∀ a ∈ D, ∀ b ∈ D, a + b < q) (s : ℝ) (k : ℕ) :
    ∑ n ∈ range (q ^ k), (sumRep (digitFamily q D) n : ℝ) ^ s =
      (∑ r ∈ range q, (sumRep (D : Set ℕ) r : ℝ) ^ s) ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, sum_range_one, sumRep_digitFamily_eq_prod_digits hq hD h0 hnc]
    simp
  | succ k ih =>
    rw [pow_succ q, sum_range_mul_radix, pow_succ, ← ih, sum_mul]
    refine sum_congr rfl fun t _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun r hr => ?_
    rw [sumRep_digitFamily_add_mul_of_noCarry hq hD h0 hnc (mem_range.mp hr),
      Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), mul_comm]

/-- A positive moment bounds the number of large representation counts in one radix shell. -/
theorem ncard_rpow_le_sumRep_digitFamily_shell_of_noCarry {q : ℕ} {D : Finset ℕ} {α s : ℝ}
    (hq : 1 < q) (hD : D ⊆ range q) (h0 : 0 ∈ D)
    (hnc : ∀ a ∈ D, ∀ b ∈ D, a + b < q) (hα : 0 ≤ α) (hs : 0 < s) (k : ℕ) :
    (({n : ℕ | (n : ℝ) ^ α ≤ (sumRep (digitFamily q D) n : ℝ)} ∩
      Set.Ico (q ^ k) (q ^ (k + 1))).ncard : ℝ) ≤
      (∑ r ∈ range q, (sumRep (D : Set ℕ) r : ℝ) ^ s) *
        ((q : ℝ) ^ (-(s * α)) * ∑ r ∈ range q, (sumRep (D : Set ℕ) r : ℝ) ^ s) ^ k := by
  classical
  let R (n : ℕ) : ℝ := sumRep (digitFamily q D) n
  let E := (range (q ^ (k + 1))).filter fun n => q ^ k ≤ n ∧ (n : ℝ) ^ α ≤ R n
  let U := ((q : ℝ) ^ (s * α)) ^ k
  let M := ∑ r ∈ range q, (sumRep (D : Set ℕ) r : ℝ) ^ s
  have hqR : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hU : 0 < U := by dsimp [U]; positivity
  have hset : {n : ℕ | (n : ℝ) ^ α ≤ R n} ∩ Set.Ico (q ^ k) (q ^ (k + 1)) = (E : Set ℕ) := by
    ext n
    simp [E, and_assoc, and_left_comm, and_comm]
  have hpoint (n : ℕ) (hn : n ∈ E) : U ≤ R n ^ s := by
    obtain ⟨_, hlo, hrep⟩ := mem_filter.mp hn
    calc
      U = ((q : ℝ) ^ k) ^ (s * α) := Real.rpow_pow_comm hqR.le _ _
      _ ≤ (n : ℝ) ^ (s * α) := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hlo)
        (mul_nonneg hs.le hα)
      _ = ((n : ℝ) ^ α) ^ s := by rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_comm]
      _ ≤ R n ^ s := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hrep hs.le
  have hweighted : (E.card : ℝ) * U ≤ M ^ (k + 1) := calc
    (E.card : ℝ) * U = ∑ _n ∈ E, U := by simp
    _ ≤ ∑ n ∈ E, R n ^ s := sum_le_sum hpoint
    _ ≤ ∑ n ∈ range (q ^ (k + 1)), R n ^ s :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun n _ _ =>
        Real.rpow_nonneg (Nat.cast_nonneg _) _
    _ = M ^ (k + 1) := sum_range_sumRep_digitFamily_rpow_of_noCarry hq hD h0 hnc s _
  change (({n : ℕ | (n : ℝ) ^ α ≤ R n} ∩ _).ncard : ℝ) ≤ M * ((q : ℝ) ^ (-(s * α)) * M) ^ k
  rw [hset, Set.ncard_coe_finset]
  calc
    (E.card : ℝ) ≤ M ^ (k + 1) / U := (le_div_iff₀ hU).mpr hweighted
    _ = _ := by rw [Real.rpow_neg hqR.le, mul_pow, inv_pow, pow_succ, div_eq_mul_inv]; ring

/-- Geometric bounds on successive radix shells give density zero whenever the
growth factor is strictly below the radix. -/
private theorem hasDensity_zero_of_radix_shell_bound {S : Set ℕ} {q : ℕ} (hq : 1 < q)
    {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B) (hBq : B < q)
    (hshell : ∀ k : ℕ, ((S ∩ Set.Ico (q ^ k) (q ^ (k + 1))).ncard : ℝ) ≤ M * B ^ k) :
    S.HasDensity 0 := by
  have hqR : (1 : ℝ) < q := by exact_mod_cast hq
  let b := max (((q : ℝ) + 1) / 2) B
  have hb : 1 < b := lt_of_lt_of_le (by linarith : 1 < ((q : ℝ) + 1) / 2) (le_max_left ..)
  have hbq : b < q := max_lt (by linarith) hBq
  let C := max 1 (M / (b - 1))
  have hC : 1 ≤ C := le_max_left ..
  have hMC : M ≤ C * (b - 1) := (div_le_iff₀ (sub_pos.mpr hb)).mp (le_max_right ..)
  refine hasDensity_zero_of_radix_bound hq (C := C) (ρ := b / q) (by linarith) (by positivity)
    ((div_lt_one (by positivity)).mpr hbq) fun k => ?_
  have hcancel : (q : ℝ) * (b / q) = b := by field_simp
  rw [hcancel]
  induction k with
  | zero =>
    have hbase : (S ∩ Set.Iio 1).ncard ≤ 1 := by
      simpa only [Nat.ncard_Iio] using Set.ncard_inter_le_ncard_right S (Set.Iio 1)
    simpa using (le_trans (by exact_mod_cast hbase : ((S ∩ Set.Iio 1).ncard : ℝ) ≤ 1) hC)
  | succ k ih =>
    let L := S ∩ Set.Iio (q ^ k)
    let H := S ∩ Set.Ico (q ^ k) (q ^ (k + 1))
    have hsub : S ∩ Set.Iio (q ^ (k + 1)) ⊆ L ∪ H := by
      rintro n ⟨hn, hlt⟩
      by_cases h : n < q ^ k
      · exact Or.inl ⟨hn, h⟩
      · exact Or.inr ⟨hn, le_of_not_gt h, hlt⟩
    have hL : L.Finite := (Set.finite_Iio _).subset Set.inter_subset_right
    have hH : H.Finite := (Set.finite_Ico ..).subset Set.inter_subset_right
    calc
      ((S ∩ Set.Iio (q ^ (k + 1))).ncard : ℝ) ≤ (L.ncard : ℝ) + H.ncard := by
        exact_mod_cast (Set.ncard_le_ncard hsub (hL.union hH)).trans (Set.ncard_union_le L H)
      _ ≤ C * b ^ k + M * B ^ k := add_le_add ih (hshell k)
      _ ≤ C * b ^ k + (C * (b - 1)) * b ^ k :=
        add_le_add le_rfl (mul_le_mul hMC (pow_le_pow_left₀ hB (le_max_right ..) k)
          (pow_nonneg hB _) (hM.trans hMC))
      _ = C * b ^ (k + 1) := by rw [pow_succ]; ring

/-- Above the mean digit logarithm divided by `log q`, targets whose representation
count reaches the corresponding power have natural density zero. -/
theorem hasDensity_zero_rpow_le_sumRep_digitFamily_of_noCarry {q : ℕ} {D : Finset ℕ} {α : ℝ}
    (hq : 1 < q) (hD : D ⊆ range q) (h0 : 0 ∈ D)
    (hnc : ∀ a ∈ D, ∀ b ∈ D, a + b < q)
    (hcover : ∀ r < q, 1 ≤ sumRep (D : Set ℕ) r)
    (hgap : ∑ r ∈ range q, Real.log (sumRep (D : Set ℕ) r) < α * q * Real.log q) :
    {n : ℕ | (n : ℝ) ^ α ≤ (sumRep (digitFamily q D) n : ℝ)}.HasDensity 0 := by
  let d (r : ℕ) : ℝ := sumRep (D : Set ℕ) r
  have hd (r : ℕ) (hr : r < q) : 1 ≤ d r := by
    dsimp [d]
    exact_mod_cast hcover r hr
  have hlog : 0 ≤ ∑ r ∈ range q, Real.log (d r) :=
    sum_nonneg fun r hr => Real.log_nonneg (hd r (mem_range.mp hr))
  have hα : 0 ≤ α := by
    by_contra! hn
    have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hn.le (Nat.cast_nonneg q))
      (Real.log_nonneg (by exact_mod_cast hq.le : (1 : ℝ) ≤ q))
    exact (not_lt_of_ge this) (hlog.trans_lt hgap)
  have hinv : -α * q * Real.log q < ∑ r ∈ range q, Real.log (d r)⁻¹ := by
    simpa only [Real.log_inv, sum_neg_distrib, neg_mul, neg_lt_neg_iff] using hgap
  obtain ⟨s, hs, hlt⟩ := exists_digit_tilt_lt (by omega : 0 < q)
    (d := fun r => (d r)⁻¹) (fun r hr => inv_pos.mpr (lt_of_lt_of_le zero_lt_one (hd r hr))) hinv
  simp only [mul_neg, ← Real.rpow_neg_eq_inv_rpow, neg_neg] at hlt
  exact hasDensity_zero_of_radix_shell_bound hq (Finset.sum_nonneg fun _ _ =>
    Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity) hlt
    (ncard_rpow_le_sumRep_digitFamily_shell_of_noCarry hq hD h0 hnc hα hs)

end ErdosSwarm.Erdos28Windows

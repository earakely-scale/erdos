import ErdosSwarm.Erdos28DigitSumset
import ErdosSwarm.Erdos28DigitUpperTail

/-!
# The typical representation exponent on a radix sumset

In radix `q ≥ 2`, take `0 ∈ D ⊆ range q` with all digit sums below `q` and
at least two distinct sums. Let `A` be the corresponding digit family.
Among the represented targets `n ∈ A + A`, the exponent of the ordered
representation count concentrates at the mean of `log (sumRep D r)` over
`r ∈ D + D`, divided by `log q`.

For nonzero exponents Lean's real power of zero is zero, so the digit moments
in `Erdos28DigitUpperTail` sum over `D + D`. A negative moment controls small
counts on a prefix, and a positive moment controls large counts on a shell.
The prefix formula in
`Erdos28DigitSumset` supplies the denominator `|D + D|^k` in relative density.
-/

namespace ErdosSwarm.Erdos28Windows

open AdditiveCombinatorics Finset
open scoped Pointwise

private theorem sumRep_pos_of_mem_digit_sumset {D : Finset ℕ} {r : ℕ} (hr : r ∈ D + D) :
    0 < sumRep (D : Set ℕ) r :=
  Nat.pos_of_ne_zero fun hz =>
    (Erdos28.sumRep_eq_zero_iff_not_mem_add _ _).mp hz (by rwa [← coe_add])

private theorem sum_digit_rpow_eq_sum_on_sumset {q : ℕ} {D : Finset ℕ} {s : ℝ}
    (hnc : ∀ a ∈ D, ∀ b ∈ D, a + b < q) (hs : s ≠ 0) :
    ∑ r ∈ range q, (sumRep (D : Set ℕ) r : ℝ) ^ s =
      ∑ r ∈ D + D, (sumRep (D : Set ℕ) r : ℝ) ^ s := by
  symm
  apply sum_subset (by simpa only [add_subset_iff, mem_range] using hnc)
  intro r _ hmiss
  have hz := (Erdos28.sumRep_eq_zero_iff_not_mem_add (D : Set ℕ) r).mpr (by rwa [← coe_add])
  rw [hz, Nat.cast_zero, Real.zero_rpow hs]

/-- The negative moment bounds the number of represented targets in a radix
prefix whose representation count is at most the given power. -/
theorem ncard_sumRep_digitFamily_le_rpow_on_sumset {q : ℕ} {D : Finset ℕ} {α s : ℝ}
    (hq : 1 < q) (hD : D ⊆ range q) (h0 : 0 ∈ D)
    (hnc : ∀ a ∈ D, ∀ b ∈ D, a + b < q) (hα : 0 ≤ α) (hs : 0 < s) (k : ℕ) :
    ((({n : ℕ | (sumRep (digitFamily q D) n : ℝ) ≤ (n : ℝ) ^ α} ∩
      (digitFamily q D + digitFamily q D)) ∩ Set.Iio (q ^ k)).ncard : ℝ) ≤
      ((q : ℝ) ^ (s * α) * ∑ r ∈ D + D, (sumRep (D : Set ℕ) r : ℝ) ^ (-s)) ^ k := by
  rw [mul_pow, ← sum_digit_rpow_eq_sum_on_sumset hnc (neg_ne_zero.mpr hs.ne'),
    ← sum_range_sumRep_digitFamily_rpow_of_noCarry hq hD h0 hnc]
  apply ncard_le_of_radix_neg_moment _ hα hs k
  rintro n ⟨hcap, hmem⟩ _
  exact ⟨Nat.pos_of_ne_zero fun hz => (Erdos28.sumRep_eq_zero_iff_not_mem_add _ _).mp hz hmem, hcap⟩

/-- Below the support digit log-mean exponent, small representation counts
have density zero relative to the represented targets. -/
theorem hasDensity_zero_sumRep_digitFamily_le_rpow_on_sumset {q : ℕ} {D : Finset ℕ} {α : ℝ}
    (hq : 1 < q) (hD : D ⊆ range q) (h0 : 0 ∈ D)
    (hnc : ∀ a ∈ D, ∀ b ∈ D, a + b < q) (hm : 1 < (D + D).card) (hα : 0 ≤ α)
    (hgap : α < (∑ r ∈ D + D, Real.log (sumRep (D : Set ℕ) r)) /
      ((D + D).card * Real.log q)) :
    {n : ℕ | (sumRep (digitFamily q D) n : ℝ) ≤ (n : ℝ) ^ α}.HasDensity 0
      (digitFamily q D + digitFamily q D) := by
  have hmR : (1 : ℝ) < (D + D).card := by exact_mod_cast hm
  have hden := mul_pos (zero_lt_one.trans hmR) (Real.log_pos (by exact_mod_cast hq : (1 : ℝ) < q))
  have hgap' := (lt_div_iff₀ hden).mp hgap
  obtain ⟨s, hs, hlt⟩ := exists_finset_digit_tilt_lt (by omega : 0 < q)
    (d := fun r => (sumRep (D : Set ℕ) r : ℝ))
    (fun _ hr => Nat.cast_pos.mpr (sumRep_pos_of_mem_digit_sumset hr))
    (by simpa only [mul_assoc] using hgap')
  refine hasDensity_zero_of_relative_radix_bound hq (C := 1) zero_le_one (by positivity) hlt
    (fun k => by exact_mod_cast (ncard_digitFamily_add_self_inter_Iio_pow hq h0 hnc k).ge) ?_
  intro k
  simpa only [one_mul] using ncard_sumRep_digitFamily_le_rpow_on_sumset hq hD h0 hnc hα hs k

/-- Above the support digit log-mean exponent, large representation counts
have density zero relative to the represented targets. -/
theorem hasDensity_zero_rpow_le_sumRep_digitFamily_on_sumset {q : ℕ} {D : Finset ℕ} {β : ℝ}
    (hq : 1 < q) (hD : D ⊆ range q) (h0 : 0 ∈ D)
    (hnc : ∀ a ∈ D, ∀ b ∈ D, a + b < q) (hm : 1 < (D + D).card)
    (hgap : (∑ r ∈ D + D, Real.log (sumRep (D : Set ℕ) r)) /
      ((D + D).card * Real.log q) < β) :
    {n : ℕ | (n : ℝ) ^ β ≤ (sumRep (digitFamily q D) n : ℝ)}.HasDensity 0
      (digitFamily q D + digitFamily q D) := by
  let d (r : ℕ) : ℝ := sumRep (D : Set ℕ) r
  have hd (r : ℕ) (hr : r ∈ D + D) : 1 ≤ d r := by
    dsimp only [d]
    exact_mod_cast (show 1 ≤ sumRep (D : Set ℕ) r from sumRep_pos_of_mem_digit_sumset hr)
  have hmR : (1 : ℝ) < (D + D).card := by exact_mod_cast hm
  have hden := mul_pos (zero_lt_one.trans hmR) (Real.log_pos (by exact_mod_cast hq : (1 : ℝ) < q))
  have hlog : 0 ≤ ∑ r ∈ D + D, Real.log (d r) := sum_nonneg fun r hr => Real.log_nonneg (hd r hr)
  have hβ : 0 ≤ β := (div_nonneg hlog hden.le).trans hgap.le
  obtain ⟨s, hs, hlt⟩ := exists_finset_digit_upper_tilt_lt (d := d) (by omega : 0 < q)
    (fun r hr => zero_lt_one.trans_le (hd r hr))
    (by simpa only [mul_assoc] using (div_lt_iff₀ hden).mp hgap)
  rw [← sum_digit_rpow_eq_sum_on_sumset hnc hs.ne'] at hlt
  apply hasDensity_zero_of_relative_radix_shell_bound hq hmR
    (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity) hlt
    (fun k => by exact_mod_cast (ncard_digitFamily_add_self_inter_Iio_pow hq h0 hnc k).ge)
  intro k
  refine le_trans ?_ (ncard_rpow_le_sumRep_digitFamily_shell_of_noCarry hq hD h0 hnc hβ hs k)
  exact_mod_cast Set.ncard_le_ncard (Set.inter_subset_inter_left _ Set.inter_subset_left)

end ErdosSwarm.Erdos28Windows

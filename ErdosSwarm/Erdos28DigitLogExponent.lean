import ErdosSwarm.Erdos28DigitBlockLogMean
import ErdosSwarm.Erdos28DigitLogVariance
import Mathlib.Analysis.Subadditive

/-!
# The limiting block log exponent for radix digit families in Erdős #28

For the ordered representation count of a digit family, let `L(k)` be the mean of its
logarithm below `q ^ k`. Ordinary coverage of the radix digits makes `L` superadditive.
Fekete's lemma identifies the limit of `L(k) / (k * log q)` with the supremum over
positive block lengths. Every smaller nonnegative exponent gives a density-zero lower
tail. When digit sums produce no carry, the exact logarithmic moment on represented
words evaluates the supremum using a single digit.
-/

namespace ErdosSwarm.Erdos28Windows

open AdditiveCombinatorics Filter Finset
open scoped Topology Pointwise

/-- The supremum of the normalized block log means over all positive word lengths. -/
noncomputable def digitLogExponent (q : ℕ) (D : Finset ℕ) : ℝ :=
  sSup ((fun k : ℕ => digitBlockLogMean q D k / ((k : ℝ) * Real.log q)) '' Set.Ici 1)

private theorem block_mean_le_mul_log {q : ℕ} (D : Finset ℕ) (hq : 1 < q) (k : ℕ) :
    digitBlockLogMean q D k ≤ (k : ℝ) * Real.log q := by
  classical
  have hlog : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  apply (div_le_iff₀ (pow_pos (Nat.cast_pos.mpr (by omega : 0 < q)) k)).mpr
  calc
    ∑ n ∈ range (q ^ k), Real.log (sumRep (digitFamily q D) n)
        ≤ ∑ _n ∈ range (q ^ k), (k : ℝ) * Real.log q := by
          refine sum_le_sum fun n hn => ?_
          have hcount : sumRep (digitFamily q D) n ≤ n + 1 := by
            rw [sumRep_def, ← Finset.Nat.card_antidiagonal n]
            exact card_filter_le _ _
          by_cases hz : sumRep (digitFamily q D) n = 0
          · rw [hz, Nat.cast_zero, Real.log_zero]
            positivity
          · rw [← Real.log_pow]
            exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz))
              (by exact_mod_cast hcount.trans (mem_range.mp hn))
    _ = _ := by simp [mul_comm]

private theorem normalized_mean_le_one {q k : ℕ} (D : Finset ℕ) (hq : 1 < q) (hk : 0 < k) :
    digitBlockLogMean q D k / ((k : ℝ) * Real.log q) ≤ 1 :=
  (div_le_one (mul_pos (Nat.cast_pos.mpr hk) (Real.log_pos (by exact_mod_cast hq)))).mpr
    (block_mean_le_mul_log D hq k)

/-- Each positive block gives a lower bound for the limiting exponent. -/
theorem normalized_digitBlockLogMean_le {q k : ℕ} (D : Finset ℕ) (hq : 1 < q) (hk : 0 < k) :
    digitBlockLogMean q D k / ((k : ℝ) * Real.log q) ≤ digitLogExponent q D := by
  unfold digitLogExponent
  apply le_csSup
  · refine ⟨1, ?_⟩
    rintro _ ⟨j, hj, rfl⟩
    exact normalized_mean_le_one D hq hj
  · exact ⟨k, hk, rfl⟩

/-- The exponent bounds the block log mean at every length, including the empty word. -/
theorem digitBlockLogMean_le_digitLogExponent_mul {q : ℕ} (D : Finset ℕ) (hq : 1 < q) (k : ℕ) :
    digitBlockLogMean q D k ≤ digitLogExponent q D * k * Real.log q := by
  rcases k.eq_zero_or_pos with rfl | hk
  · simpa using block_mean_le_mul_log D hq 0
  · rw [mul_assoc]
    exact (div_le_iff₀ (mul_pos (Nat.cast_pos.mpr hk) (Real.log_pos (by exact_mod_cast hq)))).mp
      (normalized_digitBlockLogMean_le D hq hk)

/-- The normalized exponent is in the unit interval for any digit alphabet in radix `q ≥ 2`. -/
theorem digitLogExponent_mem_Icc {q : ℕ} (D : Finset ℕ) (hq : 1 < q) :
    digitLogExponent q D ∈ Set.Icc 0 1 := by
  constructor
  · refine le_trans ?_ (normalized_digitBlockLogMean_le D hq (k := 1) (by decide))
    unfold digitBlockLogMean
    have hlog : 0 ≤ Real.log q := (Real.log_pos (by exact_mod_cast hq)).le
    positivity
  · apply csSup_le (Set.nonempty_Ici.image _)
    rintro _ ⟨k, hk, rfl⟩
    exact normalized_mean_le_one D hq hk

private theorem exists_block_above {q : ℕ} {D : Finset ℕ} {a : ℝ}
    (ha : a < digitLogExponent q D) :
    ∃ k : ℕ, 0 < k ∧ a < digitBlockLogMean q D k / ((k : ℝ) * Real.log q) := by
  obtain ⟨_, ⟨k, hk, rfl⟩, h⟩ := exists_lt_of_lt_csSup (Set.nonempty_Ici.image _) ha
  exact ⟨k, hk, h⟩

/-- Fekete's lemma for the block log means of a digit alphabet with ordinary coverage. -/
theorem tendsto_digitBlockLogMean_div {q : ℕ} {D : Finset ℕ} (hq : 1 < q) (hD : D ⊆ range q)
    (hcover : ∀ r < q, ∃ a ∈ D, ∃ b ∈ D, a + b = r) :
    Tendsto (fun k : ℕ => digitBlockLogMean q D k / ((k : ℝ) * Real.log q)) atTop
      (𝓝 (digitLogExponent q D)) := by
  have hlog : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  let u := fun k : ℕ => -(digitBlockLogMean q D k / Real.log q)
  have hu : Subadditive u := by
    intro j k
    dsimp [u]
    rw [← neg_add, neg_le_neg_iff, ← add_div]
    exact div_le_div_of_nonneg_right (digitBlockLogMean_superadditive hq hD hcover j k) hlog.le
  have hratio (k : ℕ) : u k / k = -(digitBlockLogMean q D k / ((k : ℝ) * Real.log q)) := by
    dsimp only [u]
    ring
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨b, hb, hab⟩ := exists_block_above ha
    have hh := hu.eventually_div_lt_of_div_lt (L := -a) hb.ne' (by rwa [hratio, neg_lt_neg_iff])
    simpa only [hratio, neg_lt_neg_iff] using hh
  · intro a ha
    exact (eventually_ge_atTop 1).mono fun k hk => (normalized_digitBlockLogMean_le D hq hk).trans_lt ha

/-- Every nonnegative exponent strictly below the block supremum has a density-zero lower tail. -/
theorem hasDensity_zero_sumRep_digitFamily_le_rpow_of_lt_digitLogExponent {q : ℕ} {D : Finset ℕ}
    {α : ℝ} (hq : 1 < q) (hD : D ⊆ range q)
    (hcover : ∀ r < q, ∃ a ∈ D, ∃ b ∈ D, a + b = r) (hα : 0 ≤ α)
    (hlt : α < digitLogExponent q D) :
    {n : ℕ | (sumRep (digitFamily q D) n : ℝ) ≤ (n : ℝ) ^ α}.HasDensity 0 := by
  obtain ⟨k, hk, h⟩ := exists_block_above hlt
  have hlog : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  apply hasDensity_zero_sumRep_digitFamily_le_rpow_of_block_log_mean hq hD hcover hk hα
  simpa only [mul_assoc] using (lt_div_iff₀ (mul_pos (Nat.cast_pos.mpr hk) hlog)).mp h

/-- For a covering alphabet with no carries, the limiting exponent is its single-digit
mean log representation count divided by the logarithm of the radix. -/
theorem digitLogExponent_eq_of_noCarry {q : ℕ} {D : Finset ℕ} (hq : 1 < q) (hD : D ⊆ range q)
    (hcover : ∀ r < q, ∃ a ∈ D, ∃ b ∈ D, a + b = r)
    (hnc : ∀ a ∈ D, ∀ b ∈ D, a + b < q) :
    digitLogExponent q D =
      (∑ r ∈ range q, Real.log (sumRep (D : Set ℕ) r)) / ((q : ℝ) * Real.log q) := by
  have hsum : D + D = range q := by
    ext r
    rw [Finset.mem_add, mem_range]
    exact ⟨fun ⟨a, ha, b, hb, e⟩ => e ▸ hnc a ha b hb, hcover r⟩
  obtain ⟨a, ha, b, _, hab⟩ := hcover 0 (by omega)
  have h0 : 0 ∈ D := (show a = 0 by omega) ▸ ha
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hlog : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  have hval (k : ℕ) (hk : 0 < k) :
      digitBlockLogMean q D k / ((k : ℝ) * Real.log q) =
        (∑ r ∈ range q, Real.log (sumRep (D : Set ℕ) r)) / ((q : ℝ) * Real.log q) := by
    have hfull : digitBlock q (range q) k = range (q ^ k) :=
      eq_of_subset_of_card_le (digitBlock_subset_range Subset.rfl k)
        (by simp [card_digitBlock (D := range q) Subset.rfl])
    have h := sum_log_sumRep_digitBlock_support hq hD h0 hnc k
    rw [digitSumLogMean, hsum, hfull, card_range] at h
    rw [digitBlockLogMean, h]
    have hk' : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
    field_simp [hk', hq0.ne', hlog.ne']
  apply le_antisymm
  · apply csSup_le (Set.nonempty_Ici.image _)
    rintro _ ⟨k, hk, rfl⟩
    exact (hval k hk).le
  · exact (hval 1 (by decide)).symm.le.trans (normalized_digitBlockLogMean_le D hq (by decide))

end ErdosSwarm.Erdos28Windows

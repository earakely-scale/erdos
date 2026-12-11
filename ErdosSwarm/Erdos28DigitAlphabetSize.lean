import ErdosSwarm.Erdos28DigitLogExponentUpper
import ErdosSwarm.Erdos28DigitPrefixTotals
import ErdosSwarm.Erdos1193SumRep
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Alphabet size and the typical exponent in Erdős #28

For a radix `q ≥ 2`, suppose every digit is an ordinary sum of two digits of `D`.
If `h` is the size of the alphabet, the `k`-digit block has `h^k` elements. Its
ordered pairs give at most `h^(2k)` representations in total below `q^k`. Jensen's
inequality bounds the mean logarithm of the representation counts by the logarithm
of their mean. Consequently the typical exponent is at most
`(2 log h − log q) / log q`. The digit one has two ordered representations and gives
the positive lower bound `log 2 / (q log q)`. The exponent reaches one exactly for
the full alphabet, whose ordered representation count at `n` is `n + 1`.
-/

namespace ErdosSwarm.Erdos28Windows

open AdditiveCombinatorics Finset

variable {q : ℕ} {D : Finset ℕ}

/-- The finite upper bound on the block log mean from all ordered pairs of digit words. -/
theorem digitBlockLogMean_le_card (hq : 1 < q) (hD : D ⊆ range q)
    (hcover : ∀ r < q, ∃ a ∈ D, ∃ b ∈ D, a + b = r) (k : ℕ) :
    digitBlockLogMean q D k ≤ (k : ℝ) * (2 * Real.log D.card - Real.log q) := by
  have hq0 : 0 < q := by omega
  obtain ⟨a, ha, b, _, hab⟩ := hcover 0 hq0
  have h0 : 0 ∈ D := (show a = 0 by omega) ▸ ha
  have hd : 0 < (D.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨0, h0⟩)
  have hN : 0 < (q : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hq0) _
  let R (n : ℕ) : ℝ := sumRep (digitFamily q D) n
  have hR (n : ℕ) : 0 < R n := Nat.cast_pos.mpr
    (Nat.one_le_two_pow.trans (two_pow_onesCount_le_sumRep hq hD hcover n))
  have hcount : ∑ n ∈ range (q ^ k), sumRep (digitFamily q D) n ≤ (D.card ^ k) ^ 2 := calc
    _ = digitPrefixTotal q D k := sum_congr rfl fun n hn =>
      sumRep_digitFamily_eq_block_of_lt hq0 h0 (mem_range.mp hn)
    _ ≤ _ := by
      rw [digitPrefixTotal_eq_card, pow_two, ← card_digitBlock hD k, ← card_product]
      exact card_filter_le _ _
  have hsum : ∑ n ∈ range (q ^ k), R n ≤ ((D.card : ℝ) ^ k) ^ 2 := by
    dsimp only [R]
    exact_mod_cast hcount
  have hw : ∑ _n ∈ range (q ^ k), ((q : ℝ) ^ k)⁻¹ = 1 := by
    simp [Nat.cast_pow, hN.ne']
  have hj := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (p := R) (fun _ _ => inv_nonneg.mpr hN.le) hw (fun n _ => hR n)
  calc
    digitBlockLogMean q D k ≤ Real.log ((∑ n ∈ range (q ^ k), R n) / (q : ℝ) ^ k) := by
      simpa only [digitBlockLogMean, R, smul_eq_mul, ← mul_sum, div_eq_inv_mul] using hj
    _ ≤ Real.log (((D.card : ℝ) ^ k) ^ 2 / (q : ℝ) ^ k) := by
      apply Real.log_le_log _ (div_le_div_of_nonneg_right hsum hN.le)
      exact div_pos (sum_pos (fun n _ => hR n) ⟨0, mem_range.mpr (pow_pos hq0 k)⟩) hN
    _ = _ := by
      rw [Real.log_div (pow_ne_zero _ (pow_ne_zero _ hd.ne')) hN.ne']
      simp only [Real.log_pow, Nat.cast_ofNat]
      ring

/-- The alphabet-size upper bound for the typical representation exponent, with carries allowed. -/
theorem digitLogExponent_le_card (hq : 1 < q) (hD : D ⊆ range q)
    (hcover : ∀ r < q, ∃ a ∈ D, ∃ b ∈ D, a + b = r) :
    digitLogExponent q D ≤ (2 * Real.log D.card - Real.log q) / Real.log q := by
  have hlog : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  apply csSup_le (Set.nonempty_Ici.image _)
  rintro _ ⟨k, hk, rfl⟩
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  change digitBlockLogMean q D k / ((k : ℝ) * Real.log q) ≤ _
  rw [← div_div]
  apply div_le_div_of_nonneg_right _ hlog.le
  apply (div_le_iff₀ hk0).mpr
  simpa only [mul_comm (k : ℝ)] using digitBlockLogMean_le_card hq hD hcover k

/-- The two ordered representations of the digit one give this uniform positive lower bound. -/
theorem log_two_div_le_digitLogExponent (hq : 1 < q) (hD : D ⊆ range q)
    (hcover : ∀ r < q, ∃ a ∈ D, ∃ b ∈ D, a + b = r) :
    Real.log 2 / ((q : ℝ) * Real.log q) ≤ digitLogExponent q D := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hlog : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  have h1 : 2 ≤ sumRep (digitFamily q D) 1 := by
    simpa [onesCount, Nat.digits_of_lt q 1 one_ne_zero hq] using
      two_pow_onesCount_le_sumRep hq hD hcover 1
  have hs : Real.log 2 ≤ ∑ n ∈ range q, Real.log (sumRep (digitFamily q D) n) := calc
    Real.log 2 ≤ Real.log (sumRep (digitFamily q D) 1) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast h1)
    _ ≤ _ := single_le_sum (f := fun n => Real.log (sumRep (digitFamily q D) n))
      (fun n _ => Real.log_nonneg (by
        exact_mod_cast Nat.one_le_two_pow.trans (two_pow_onesCount_le_sumRep hq hD hcover n)))
      (mem_range.mpr hq)
  rw [← div_div]
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hs hq0.le) hlog.le).trans ?_
  simpa only [digitBlockLogMean, pow_one, Nat.cast_one, one_mul] using
    normalized_digitBlockLogMean_le D hq (k := 1) (by decide)

/-- Every covering digit alphabet has a positive typical representation exponent. -/
theorem digitLogExponent_pos (hq : 1 < q) (hD : D ⊆ range q)
    (hcover : ∀ r < q, ∃ a ∈ D, ∃ b ∈ D, a + b = r) : 0 < digitLogExponent q D :=
  (div_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2))
    (mul_pos (Nat.cast_pos.mpr (by omega)) (Real.log_pos (by exact_mod_cast hq)))).trans_le
    (log_two_div_le_digitLogExponent hq hD hcover)

/-- The full alphabet has exponent one because it represents `n` in `n + 1` ordered ways. -/
theorem digitLogExponent_range (hq : 1 < q) : digitLogExponent q (range q) = 1 := by
  apply le_antisymm (digitLogExponent_mem_Icc _ hq).2
  by_contra! h
  have hc : ∀ r < q, ∃ a ∈ range q, ∃ b ∈ range q, a + b = r := fun r hr =>
    ⟨r, mem_range.mpr hr, 0, mem_range.mpr (by omega), Nat.add_zero _⟩
  have hz := hasDensity_zero_rpow_le_sumRep_digitFamily_of_digitLogExponent_lt hq Subset.rfl hc h
  have hall : {n : ℕ | (n : ℝ) ^ (1 : ℝ) ≤ (sumRep (digitFamily q (range q)) n : ℝ)} =
      Set.univ := by
    apply Set.eq_univ_of_forall
    intro n
    change (n : ℝ) ^ (1 : ℝ) ≤ (sumRep (digitFamily q (range q)) n : ℝ)
    rw [digitFamily_range_eq_univ hq, Erdos1193.sumRep_univ, Real.rpow_one, Nat.cast_add_one]
    linarith
  rw [hall] at hz
  exact zero_ne_one (tendsto_nhds_unique hz Set.HasDensity.univ_nat_hasDensity_one)

/-- Among covering digit alphabets the full alphabet is the unique one with exponent one. -/
theorem digitLogExponent_eq_one_iff (hq : 1 < q) (hD : D ⊆ range q)
    (hcover : ∀ r < q, ∃ a ∈ D, ∃ b ∈ D, a + b = r) :
    digitLogExponent q D = 1 ↔ D = range q := by
  refine ⟨fun h => ?_, fun heq => heq ▸ digitLogExponent_range hq⟩
  apply eq_of_subset_of_card_le hD
  rw [card_range]
  by_contra! hlt
  obtain ⟨a, ha, _⟩ := hcover 0 (by omega)
  have hd : 0 < (D.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨a, ha⟩)
  have hh := Real.log_lt_log hd (by exact_mod_cast hlt : (D.card : ℝ) < q)
  have hu := digitLogExponent_le_card hq hD hcover
  rw [h, le_div_iff₀ (Real.log_pos (by exact_mod_cast hq)), one_mul] at hu
  linarith

/-- For the seven-digit alphabet in radix nineteen, `7³ < 19²` puts the exponent below one third. -/
theorem digits19_digitLogExponent_lt_one_third : digitLogExponent 19 digits19 < 1 / 3 := by
  have hu := digitLogExponent_le_card (by decide) digits19_subset digits19_cover
  rw [digits19_card] at hu
  norm_num only [Nat.cast_ofNat] at hu
  apply hu.trans_lt
  have h := Real.log_lt_log (by norm_num : 0 < (7 : ℝ) ^ 3)
    (by norm_num : (7 : ℝ) ^ 3 < 19 ^ 2)
  simp only [Real.log_pow, Nat.cast_ofNat] at h
  apply (div_lt_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 19))).mpr
  linarith

end ErdosSwarm.Erdos28Windows

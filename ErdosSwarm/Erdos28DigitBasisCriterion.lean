import ErdosSwarm.Erdos28DigitCarries
import ErdosSwarm.Erdos28DigitDensity
import ErdosSwarm.Erdos28DigitPrefixTotals
import ErdosSwarm.Erdos28MomentComparison

/-!
# Cofinite sumsets of radix digit families

If two digits cannot sum to `r < q`, then appending any number of digits `q - 1`
to `r` gives another missing sum. At each appended digit a carry would require
two digits to sum to `2q - 1`, which exceeds their maximum sum `2q - 2`.
When the alphabet contains zero, leading zeros put any two summands in a common
block. Thus the missing sums persist in the union of all blocks.
-/

namespace ErdosSwarm.Erdos28Windows

open AdditiveCombinatorics Finset
open scoped Pointwise

/-- A leading zero embeds each digit block into the next one. -/
theorem digitBlock_mono {q : ℕ} {D : Finset ℕ} (h0 : 0 ∈ D) : Monotone (digitBlock q D) := by
  apply monotone_nat_of_le_succ
  intro k a ha
  exact mem_digitBlock_succ_iff.mpr ⟨0, h0, a, ha, by simp⟩

private theorem sumRep_digitBlock_missing {q r : ℕ} {D : Finset ℕ} (hq : 1 < q)
    (hD : D ⊆ range q) (hr : r < q) (hmiss : ¬ ∃ d ∈ D, ∃ e ∈ D, d + e = r)
    (k m : ℕ) :
    sumRep (digitBlock q D (m + k + 1) : Set ℕ) ((r + 1) * q ^ k - 1) = 0 := by
  have hdigit := (Erdos28.sumRep_eq_zero_iff_not_mem_add (D : Set ℕ) r).mpr hmiss
  have hcarry : sumRep (D : Set ℕ) (q + (q - 1)) = 0 := by
    apply (Erdos28.sumRep_eq_zero_iff_not_mem_add _ _).mpr
    rintro ⟨d, hd, e, he, hsum⟩
    change d + e = q + (q - 1) at hsum
    have hdlt := mem_range.mp (hD hd)
    have helt := mem_range.mp (hD he)
    omega
  induction k with
  | zero =>
    simp only [Nat.add_zero, pow_zero, Nat.mul_one, Nat.add_one_sub_one]
    simpa only [Nat.mul_zero, Nat.zero_add, if_true, hdigit, Nat.zero_mul, Nat.add_zero]
      using sumRep_digitBlock_succ_eq (by omega) hD m 0 r hr
  | succ k ih =>
    have hpos : 0 < (r + 1) * q ^ k := Nat.mul_pos (Nat.succ_pos r) (pow_pos (by omega) _)
    have hstep : (r + 1) * q ^ (k + 1) - 1 = q * ((r + 1) * q ^ k - 1) + (q - 1) := by
      have hle := Nat.le_mul_of_pos_right q hpos
      rw [pow_succ, ← Nat.mul_assoc, Nat.mul_comm ((r + 1) * q ^ k) q, Nat.mul_sub, Nat.mul_one]
      omega
    rw [hstep, sumRep_digitBlock_succ_eq (by omega) hD _ _ _ (by omega),
      ← Nat.add_assoc m k 1, ih, hcarry]
    simp

/-- A missing ordinary digit sum gives a missing family sum after any number of
trailing digits equal to `q - 1`. -/
theorem notMem_digitFamily_add_self_of_missing_digit {q r : ℕ} {D : Finset ℕ} (hq : 1 < q)
    (hD : D ⊆ range q) (h0 : 0 ∈ D) (hr : r < q)
    (hmiss : ¬ ∃ d ∈ D, ∃ e ∈ D, d + e = r) (k : ℕ) :
    (r + 1) * q ^ k - 1 ∉ digitFamily q D + digitFamily q D := by
  rintro ⟨a, ha, b, hb, hsum⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hb
  have hz := sumRep_digitBlock_missing hq hD hr hmiss k (max i j)
  apply (Erdos28.sumRep_eq_zero_iff_not_mem_add _ _).mp hz
  exact Set.mem_add.mpr ⟨a, digitBlock_mono h0 (by omega) hi,
    b, digitBlock_mono h0 (by omega) hj, hsum⟩

/-- The sumset of a zero-containing digit family is cofinite exactly when the
ordinary digit sums cover every digit below the radix. -/
theorem finite_compl_digitFamily_add_self_iff {q : ℕ} {D : Finset ℕ} (hq : 1 < q)
    (hD : D ⊆ range q) (h0 : 0 ∈ D) :
    (digitFamily q D + digitFamily q D)ᶜ.Finite ↔ ∀ r < q, ∃ d ∈ D, ∃ e ∈ D, d + e = r := by
  constructor
  · intro hfin r hr
    by_contra hmiss
    obtain ⟨M, hM⟩ := hfin.bddAbove
    have hle := hM (notMem_digitFamily_add_self_of_missing_digit hq hD h0 hr hmiss (M + 1))
    have hpow : M + 1 < q ^ (M + 1) := Nat.lt_pow_self hq
    have hmul : q ^ (M + 1) ≤ (r + 1) * q ^ (M + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos r)
    omega
  · intro hcover
    simp [digitFamily_add_self hq hcover]

/-- For each fixed bound, a cofinite digit-family sumset has more ordered
representations than the bound on a set of natural density one. -/
theorem hasDensity_one_lt_sumRep_digitFamily_of_cofinite {q : ℕ} {D : Finset ℕ} (hq : 1 < q)
    (hD : D ⊆ range q) (h0 : 0 ∈ D) (hfin : (digitFamily q D + digitFamily q D)ᶜ.Finite)
    (B : ℕ) : {n | B < sumRep (digitFamily q D) n}.HasDensity 1 :=
  hasDensity_one_lt_sumRep_digitFamily hq hD
    ((finite_compl_digitFamily_add_self_iff hq hD h0).mp hfin) B

end ErdosSwarm.Erdos28Windows

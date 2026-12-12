import ErdosSwarm.Erdos28CarryBracket
import ErdosSwarm.Erdos28DigitAlphabetSize
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# A power saving in both representation tails for digit families

Let `τ` be the typical representation exponent of a covering digit alphabet.
For each `ε > 0`, the number of targets below `N` with at most `n^(τ−ε)` or at least
`n^(τ+ε)` ordered representations is bounded by `C N^(1−δ)`, with `0 < δ < 1`.

Regroup the digits until the lower and upper finite brackets lie inside the desired interval.
Negative and positive moments then bound the two counts on each shell by geometric sequences
with bases below the regrouped radix. Summing the shells gives a power bound at every cutoff.
-/

namespace ErdosSwarm.Erdos28Windows

open AdditiveCombinatorics Finset

private theorem powerSaving_of_shell_bound {S : Set ℕ} {q : ℕ} (hq : 1 < q)
    {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B) (hBq : B < q)
    (hshell : ∀ k : ℕ, ((S ∩ Set.Ico (q ^ k) (q ^ (k + 1))).ncard : ℝ) ≤ M * B ^ k) :
    ∃ C > (0 : ℝ), ∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ N : ℕ, 1 ≤ N →
      ((S ∩ Set.Iio N).ncard : ℝ) ≤ C * (N : ℝ) ^ (1 - δ) := by
  have hqR : (1 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨b, ⟨hb, hbq⟩, C, hC, hprefix⟩ :=
    exists_radix_prefix_bound_of_shell_bound hq hqR hM hB hBq hshell
  let θ := Real.logb q b
  have hθ : 0 < θ := Real.logb_pos hqR hb
  have hb0 := zero_lt_one.trans hb
  have hθ1 : θ < 1 := (Real.logb_lt_iff_lt_rpow hqR hb0).mpr (by simpa using hbq)
  have hpow : (q : ℝ) ^ θ = b := Real.rpow_logb (zero_lt_one.trans hqR) hqR.ne' hb0
  refine ⟨C * b, mul_pos (zero_lt_one.trans_le hC) hb0, 1 - θ, ⟨by linarith, by linarith⟩, ?_⟩
  intro N hN
  let k := Nat.log q N
  have hlo : q ^ k ≤ N := Nat.pow_log_le_self q (by omega)
  have hhi : N < q ^ (k + 1) := Nat.lt_pow_succ_log_self hq N
  have hbN : b ^ k ≤ (N : ℝ) ^ θ := calc
    b ^ k = ((q : ℝ) ^ k) ^ θ := by rw [← Real.rpow_pow_comm (Nat.cast_nonneg q), hpow]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hlo) hθ.le
  rw [sub_sub_cancel]
  calc
    ((S ∩ Set.Iio N).ncard : ℝ) ≤ (S ∩ Set.Iio (q ^ (k + 1))).ncard := by
      exact_mod_cast Set.ncard_le_ncard (Set.inter_subset_inter_right S (Set.Iio_subset_Iio hhi.le))
    _ ≤ C * b ^ (k + 1) := hprefix _
    _ = (C * b) * b ^ k := by rw [pow_succ']; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbN (mul_nonneg (zero_le_one.trans hC) hb0.le)

private theorem powerSaving_of_digit_gaps {q : ℕ} {D : Finset ℕ} {S : Set ℕ} {α β : ℝ}
    (hq : 1 < q) (hD : D ⊆ range q) (hcover : ∀ r < q, ∃ a ∈ D, ∃ b ∈ D, a + b = r)
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hlow : α * q * Real.log q < ∑ r ∈ range q, Real.log (sumRep (D : Set ℕ) r))
    (hhigh : ∑ r ∈ range q, Real.log (carryDigitCount q D r) < β * q * Real.log q)
    (hS : ∀ n ∈ S, 1 ≤ n → (sumRep (digitFamily q D) n : ℝ) ≤ (n : ℝ) ^ α ∨
      (n : ℝ) ^ β ≤ (sumRep (digitFamily q D) n : ℝ)) :
    ∃ C > (0 : ℝ), ∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ N : ℕ, 1 ≤ N →
      ((S ∩ Set.Iio N).ncard : ℝ) ≤ C * (N : ℝ) ^ (1 - δ) := by
  have hq0 : 0 < q := by omega
  have h0 : 0 ∈ D := by simpa [Nat.add_eq_zero_iff] using hcover 0 hq0
  obtain ⟨s, hs, hslt⟩ := exists_digit_tilt_lt hq0
    (d := fun r => (sumRep (D : Set ℕ) r : ℝ))
    (fun r hr => by exact_mod_cast one_le_sumRep_digit hcover hr) hlow
  obtain ⟨t, ht, htlt⟩ := exists_finset_digit_upper_tilt_lt (T := range q) hq0
    (d := fun r => (carryDigitCount q D r : ℝ))
    (fun r hr => by exact_mod_cast one_le_carryDigitCount hD hcover (mem_range.mp hr))
    (by simpa only [card_range] using hhigh)
  rw [card_range] at htlt
  let L := (q : ℝ) ^ (s * α) * ∑ r ∈ range q, (sumRep (D : Set ℕ) r : ℝ) ^ (-s)
  let M := ∑ r ∈ range q, (carryDigitCount q D r : ℝ) ^ t
  let U := (q : ℝ) ^ (-(t * β)) * M
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hU : 0 ≤ U := mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hM
  let low := {n : ℕ | (sumRep (digitFamily q D) n : ℝ) ≤ (n : ℝ) ^ α}
  let high := {n : ℕ | (n : ℝ) ^ β ≤ (sumRep (digitFamily q D) n : ℝ)}
  apply powerSaving_of_shell_bound hq (add_nonneg hL hM) (hL.trans (le_max_left L U))
    (max_lt hslt htlt)
  intro k
  let shell := Set.Ico (q ^ k) (q ^ (k + 1))
  let initial := Set.Iio (q ^ (k + 1))
  have hsub : S ∩ shell ⊆ (low ∩ initial) ∪ (high ∩ shell) := by
    rintro n ⟨hn, hnk⟩
    rcases hS n hn ((Nat.one_le_pow _ _ hq0).trans hnk.1) with hl | hh
    · exact Or.inl ⟨hl, hnk.2⟩
    · exact Or.inr ⟨hh, hnk⟩
  have hf : ((low ∩ initial) ∪ (high ∩ shell)).Finite :=
    ((Set.finite_Iio _).inter_of_right low).union ((Set.finite_Ico ..).inter_of_right high)
  calc
    ((S ∩ shell).ncard : ℝ) ≤ ((low ∩ initial).ncard : ℝ) + (high ∩ shell).ncard := by
      exact_mod_cast (Set.ncard_le_ncard hsub hf).trans (Set.ncard_union_le _ _)
    _ ≤ L ^ (k + 1) + M * U ^ k := add_le_add
      (ncard_sumRep_digitFamily_le_rpow_of_digit_counts hq hD hcover hα hs _)
      (ncard_rpow_le_sumRep_digitFamily_shell_of_carry hq hD h0 hβ ht k)
    _ ≤ (L + M) * (max L U) ^ k := by
      rw [pow_succ', add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL (le_max_left ..) _) hL)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hU (le_max_right ..) _) hM)

/-- For every positive tolerance, both tails of the typical representation exponent
together contain at most `C N^(1−δ)` targets in every prefix of length `N ≥ 1`. -/
theorem ncard_digitFamily_representation_tails_le {q : ℕ} {D : Finset ℕ} {ε : ℝ}
    (hq : 1 < q) (hD : D ⊆ range q) (hcover : ∀ r < q, ∃ a ∈ D, ∃ b ∈ D, a + b = r)
    (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ N : ℕ, 1 ≤ N →
      (({n : ℕ | (sumRep (digitFamily q D) n : ℝ) ≤ (n : ℝ) ^ (digitLogExponent q D - ε) ∨
        (n : ℝ) ^ (digitLogExponent q D + ε) ≤ (sumRep (digitFamily q D) n : ℝ)} ∩
        Set.Iio N).ncard : ℝ) ≤ C * (N : ℝ) ^ (1 - δ) := by
  let τ := digitLogExponent q D
  have hτ : 0 < τ := digitLogExponent_pos hq hD hcover
  let η := min ε (τ / 2)
  have hη : 0 < η := lt_min hε (by positivity)
  obtain ⟨b, hb, hlo, hhi, hwidth⟩ := exists_digitCarryLogUpper_bracket hq hD hcover hη
  let Q := q ^ b
  let B := digitBlock q D b
  have hQ : 1 < Q := one_lt_pow₀ hq (by omega : b ≠ 0)
  have hQR : (1 : ℝ) < Q := by exact_mod_cast hQ
  have hden : 0 < (Q : ℝ) * Real.log Q := mul_pos (zero_lt_one.trans hQR) (Real.log_pos hQR)
  have hq0 : 0 < q := by omega
  have h0 : 0 ∈ D := by simpa [Nat.add_eq_zero_iff] using hcover 0 hq0
  have hlogs : ∑ r ∈ range Q, Real.log (sumRep (digitFamily q D) r) =
      ∑ r ∈ range Q, Real.log (sumRep (B : Set ℕ) r) :=
    sum_congr rfl fun r hr => congrArg (fun x : ℕ => Real.log x)
      (sumRep_digitFamily_eq_block_of_lt hq0 h0 (mem_range.mp hr))
  have hnormalized : digitBlockLogMean q D b / ((b : ℝ) * Real.log q) =
      (∑ r ∈ range Q, Real.log (sumRep (B : Set ℕ) r)) / ((Q : ℝ) * Real.log Q) := by
    unfold digitBlockLogMean
    rw [hlogs, div_div, Nat.cast_pow, Real.log_pow]
  let L := digitBlockLogMean q D b / ((b : ℝ) * Real.log q)
  change L ≤ τ at hlo
  change τ ≤ digitCarryLogUpper q D b at hhi
  change digitCarryLogUpper q D b - L < η at hwidth
  have hηε : η ≤ ε := min_le_left ..
  have hητ : η ≤ τ / 2 := min_le_right ..
  have hlow : τ - η < L := by linarith
  have hhigh : digitCarryLogUpper q D b < τ + ε := by linarith
  rw [show L = _ from hnormalized, lt_div_iff₀ hden] at hlow
  change (∑ r ∈ range Q, Real.log (carryDigitCount Q B r)) / _ < _ at hhigh
  rw [div_lt_iff₀ hden] at hhigh
  apply powerSaving_of_digit_gaps (q := Q) (D := B) hQ (digitBlock_subset_range hD b)
    (exists_add_digitBlock hq0 hcover b) (by linarith : 0 ≤ τ - η) (by linarith : 0 ≤ τ + ε)
    (by simpa only [mul_assoc] using hlow) (by simpa only [mul_assoc] using hhigh)
  intro n hn hnpos
  rw [digitFamily_regroup hb h0]
  rcases hn with hn | hn
  · exact Or.inl (hn.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hnpos)
      (by dsimp only [τ]; linarith)))
  · exact Or.inr hn

end ErdosSwarm.Erdos28Windows

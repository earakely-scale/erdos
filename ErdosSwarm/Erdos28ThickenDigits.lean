import ErdosSwarm.Erdos28CrossDigits

/-!
# Thickening a covering digit alphabet by intervals

Replace each digit `d` by the `L` consecutive digits starting at `L*d`.
At target `L*t+u`, the low digits can add to either `u` or `L+u`.
The two counts add to `L`. If the original alphabet covers every digit,
this gives at least `L` ordered representations in all but the first
block of `L` digits. The one-digit log mean and the alphabet-size bound
then give two-sided estimates on the typical exponent in radix `L*q`.
-/

namespace ErdosSwarm.Erdos28Windows

open AdditiveCombinatorics Finset

/-- Replace each `d ∈ D` by the integer interval `[L*d, L*(d+1))`. -/
def thickenDigits (L : ℕ) (D : Finset ℕ) : Finset ℕ :=
  image₂ (fun d i => L * d + i) D (range L)

/-- The intervals attached to different digits are disjoint. -/
theorem card_thickenDigits {L : ℕ} (hL : 0 < L) (D : Finset ℕ) :
    (thickenDigits L D).card = L * D.card := by
  calc
    _ = D.card * (range L).card := card_image₂_iff.mpr (by
      rintro ⟨d, i⟩ hi ⟨e, j⟩ hj h
      have hi' : i < L := mem_range.mp hi.2
      have hj' : j < L := mem_range.mp hj.2
      change L * d + i = L * e + j at h
      exact Prod.ext
        (by simpa [Nat.mul_add_div hL, Nat.div_eq_of_lt hi', Nat.div_eq_of_lt hj'] using
          congrArg (· / L) h)
        (by simpa [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] using congrArg (· % L) h))
    _ = _ := by rw [card_range, Nat.mul_comm]

/-- Thickening an alphabet in radix `q` gives digits below `L*q`. -/
theorem thickenDigits_subset {L q : ℕ} {D : Finset ℕ} (hD : D ⊆ range q) :
    thickenDigits L D ⊆ range (L * q) := by
  intro r hr
  obtain ⟨d, hd, i, hi, rfl⟩ := mem_image₂.mp hr
  apply mem_range.mpr
  calc
    L * d + i < L * d + L := Nat.add_lt_add_left (mem_range.mp hi) _
    _ = L * (d + 1) := (Nat.mul_succ ..).symm
    _ ≤ L * q := Nat.mul_le_mul_left _ (mem_range.mp (hD hd))

/-- An ordinary digit cover stays an ordinary digit cover after thickening. -/
theorem thickenDigits_cover {L q : ℕ} {D : Finset ℕ} (hL : 0 < L)
    (hcover : ∀ t < q, ∃ a ∈ D, ∃ b ∈ D, a + b = t) (r : ℕ) (hr : r < L * q) :
    ∃ a ∈ thickenDigits L D, ∃ b ∈ thickenDigits L D, a + b = r := by
  have ht : r / L < q := (Nat.div_lt_iff_lt_mul hL).mpr (by simpa [Nat.mul_comm] using hr)
  obtain ⟨a, ha, b, hb, hab⟩ := hcover _ ht
  refine ⟨L * a + r % L, mem_image₂_of_mem ha (mem_range.mpr (Nat.mod_lt _ hL)),
    L * b + 0, mem_image₂_of_mem hb (mem_range.mpr hL), ?_⟩
  calc
    _ = r % L + L * (a + b) := by ring
    _ = r := by rw [hab, Nat.mod_add_div]

private theorem sumRep_range_low {L u : ℕ} (hu : u < L) :
    sumRep (range L : Set ℕ) u = u + 1 := by
  rw [← cnt_eq_sumRep, cnt]
  have h : (range L).filter (fun a => a ≤ u ∧ u - a ∈ range L) = range (u + 1) := by
    ext a
    simp only [mem_filter, mem_range]
    omega
  rw [h, card_range]

private theorem sumRep_range_high {L u : ℕ} (hu : u < L) :
    sumRep (range L : Set ℕ) (L + u) = L - 1 - u := by
  rw [← cnt_eq_sumRep, cnt]
  have h : (range L).filter (fun a => a ≤ L + u ∧ L + u - a ∈ range L) = Ico (u + 1) L := by
    ext a
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [h, Nat.card_Ico]
  omega

/-- Exact interpolation of two consecutive ordinary representation counts. At `t = 0`
only the first term contributes. -/
theorem sumRep_thickenDigits {L u : ℕ} (D : Finset ℕ) (t : ℕ) (hu : u < L) :
    sumRep (thickenDigits L D : Set ℕ) (L * t + u) =
      (u + 1) * sumRep (D : Set ℕ) t +
      (if t = 0 then 0 else (L - 1 - u) * sumRep (D : Set ℕ) (t - 1)) := by
  rw [thickenDigits, sumRep_place_eq (by omega : 0 < L) Subset.rfl D t u hu,
    sumRep_range_low hu, sumRep_range_high hu]

/-- Above the first block, either upper target is covered and the low-digit weights add to `L`. -/
theorem le_sumRep_thickenDigits {L q r : ℕ} {D : Finset ℕ}
    (hcover : ∀ t < q, ∃ a ∈ D, ∃ b ∈ D, a + b = t) (hl : L ≤ r) (hr : r < L * q) :
    L ≤ sumRep (thickenDigits L D : Set ℕ) r := by
  have hL : 0 < L := Nat.pos_of_mul_pos_right ((Nat.zero_le r).trans_lt hr)
  let t := r / L
  let u := r % L
  have hu : u < L := Nat.mod_lt _ hL
  have ht : t < q := (Nat.div_lt_iff_lt_mul hL).mpr (by simpa [Nat.mul_comm] using hr)
  have htpos : 0 < t := Nat.div_pos hl hL
  have heq : L * t + u = r := Nat.div_add_mod _ _
  rw [← heq, sumRep_thickenDigits D t hu, if_neg htpos.ne']
  calc
    L = (u + 1) * 1 + (L - 1 - u) * 1 := by simp; omega
    _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left _ (one_le_sumRep_digit hcover ht))
      (Nat.mul_le_mul_left _ (one_le_sumRep_digit hcover (by omega : t - 1 < q)))

/-- Typical exponent bounds for the thickening of any covering alphabet. -/
theorem thickenDigits_exponent_bounds {L q : ℕ} {D : Finset ℕ} (hL : 0 < L)
    (hq : 1 < q) (hD : D ⊆ range q) (hcover : ∀ t < q, ∃ a ∈ D, ∃ b ∈ D, a + b = t) :
    (1 - 1 / (q : ℝ)) * Real.log L ≤
      digitLogExponent (L * q) (thickenDigits L D) * Real.log (L * q : ℕ) ∧
    digitLogExponent (L * q) (thickenDigits L D) * Real.log (L * q : ℕ) ≤
      2 * Real.log D.card - Real.log q + Real.log L := by
  let Q := L * q
  let E := thickenDigits L D
  have hQ : 1 < Q := hq.trans_le (Nat.le_mul_of_pos_left q hL)
  have hLQ : L ≤ Q := Nat.le_mul_of_pos_right L (by omega)
  have hE : E ⊆ range Q := thickenDigits_subset hD
  have hEc := thickenDigits_cover hL hcover
  have hQpos : 0 < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub : (E : Set ℕ) ⊆ digitFamily Q E := fun _ hr =>
    Set.mem_iUnion.mpr ⟨1, by simpa [digitBlock] using hr⟩
  constructor
  · have hsum : ((Q : ℝ) - L) * Real.log L ≤
        ∑ r ∈ range Q, Real.log (sumRep (digitFamily Q E) r) := calc
      _ = ∑ _r ∈ Ico L Q, Real.log L := by simp [Nat.card_Ico, Nat.cast_sub hLQ]
      _ ≤ ∑ r ∈ Ico L Q, Real.log (sumRep (digitFamily Q E) r) := by
        refine sum_le_sum fun r hr => Real.log_le_log (Nat.cast_pos.mpr hL) ?_
        obtain ⟨hl, hu⟩ := mem_Ico.mp hr
        exact_mod_cast (le_sumRep_thickenDigits hcover hl hu).trans (sumRep_mono_set hsub r)
      _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg (fun r hr => mem_range.mpr (mem_Ico.mp hr).2)
          (fun r hr _ => Real.log_nonneg ?_)
        exact_mod_cast (one_le_sumRep_digit hEc (mem_range.mp hr)).trans (sumRep_mono_set hsub r)
    have hmean := digitBlockLogMean_le_digitLogExponent_mul E hQ 1
    simp only [digitBlockLogMean, pow_one, Nat.cast_one, mul_one] at hmean
    calc
      _ = (((Q : ℝ) - L) * Real.log L) / Q := by
        dsimp only [Q]
        push_cast
        field_simp [(Nat.cast_pos.mpr hL : 0 < (L : ℝ)).ne',
          (Nat.cast_pos.mpr (by omega : 0 < q) : 0 < (q : ℝ)).ne']
      _ ≤ _ := (div_le_div_of_nonneg_right hsum hQpos.le).trans hmean
  · have hu := (le_div_iff₀ (Real.log_pos (by exact_mod_cast hQ : 1 < (Q : ℝ)))).mp
        (digitLogExponent_le_card hQ hE hEc)
    obtain ⟨d, hd, _⟩ := hcover 0 (by omega)
    have hcard : 0 < (D.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨d, hd⟩)
    calc
      _ ≤ 2 * Real.log E.card - Real.log Q := hu
      _ = _ := by
        dsimp only [Q, E]
        rw [card_thickenDigits hL]
        push_cast
        rw [Real.log_mul (by positivity) hcard.ne', Real.log_mul (by positivity) (by positivity)]
        ring

/-- Thickened square-radix alphabets have typical logarithm per digit below `log (4L)`. -/
theorem thickenCrossDigits_exponent_bounds {L m : ℕ} (hL : 0 < L) (hm : 1 < m) :
    (1 - 1 / (m : ℝ) ^ 2) * Real.log L ≤
      digitLogExponent (L * m ^ 2) (thickenDigits L (crossDigits m)) * Real.log (L * m ^ 2 : ℕ) ∧
    digitLogExponent (L * m ^ 2) (thickenDigits L (crossDigits m)) * Real.log (L * m ^ 2 : ℕ) <
      Real.log (4 * (L : ℝ)) := by
  have hm0 : 0 < m := by omega
  obtain ⟨hl, hu⟩ := thickenDigits_exponent_bounds hL (one_lt_pow₀ hm (by decide : 2 ≠ 0))
    (crossDigits_subset hm0) (crossDigits_cover hm0)
  refine ⟨by simpa only [Nat.cast_pow] using hl, hu.trans_lt ?_⟩
  have hc := card_crossDigits hm0
  have hcpos : 0 < ((crossDigits m).card : ℝ) := by exact_mod_cast (by omega : 0 < (crossDigits m).card)
  have hlt : ((crossDigits m).card : ℝ) < 2 * m := by
    exact_mod_cast (by omega : (crossDigits m).card < 2 * m)
  have hlog := Real.log_lt_log hcpos hlt
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity)] at hlog
  rw [Nat.cast_pow, Real.log_pow, show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith

end ErdosSwarm.Erdos28Windows

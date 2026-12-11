import ErdosSwarm.Erdos28DigitAlphabetSize

/-!
# Covering square-radix alphabets with arbitrarily small typical exponent

In radix `m²`, take all digits below `m` and all one-digit multiples of `m`.
Quotient and remainder give an ordinary representation of every digit. Swapping
the summands gives a second representation of every positive digit. This gives
a lower bound for the one-digit log mean. The alphabet
has only `2m − 1` elements, so the alphabet-size bound gives a typical exponent
strictly below `log 2 / log m`. These positive exponents tend to zero.
-/

namespace ErdosSwarm.Erdos28Windows

open AdditiveCombinatorics Filter Finset
open scoped Pointwise Topology

/-- In base `m²`, the digits whose quotient or remainder modulo `m` is zero. -/
def crossDigits (m : ℕ) : Finset ℕ :=
  range m ∪ (range m).image (m * ·)

/-- Both parts of the alphabet lie below the radix. -/
theorem crossDigits_subset {m : ℕ} (hm : 0 < m) : crossDigits m ⊆ range (m ^ 2) := by
  intro a ha
  rcases mem_union.mp ha with h | h
  · have hm2 : m ≤ m ^ 2 := by simpa [sq] using Nat.le_mul_of_pos_right m hm
    exact mem_range.mpr ((mem_range.mp h).trans_le hm2)
  · obtain ⟨t, ht, rfl⟩ := mem_image.mp h
    exact mem_range.mpr (by simpa [sq] using Nat.mul_lt_mul_of_pos_left (mem_range.mp ht) hm)

/-- Zero is the only common element of the low digits and the multiples of `m`. -/
theorem card_crossDigits {m : ℕ} (hm : 0 < m) : (crossDigits m).card = 2 * m - 1 := by
  have hinter : range m ∩ (range m).image (m * ·) = {0} := by
    ext a
    constructor
    · intro ha
      obtain ⟨hlo, hhi⟩ := mem_inter.mp ha
      obtain ⟨t, _, rfl⟩ := mem_image.mp hhi
      have ht : t = 0 := by
        by_contra h
        exact (Nat.not_le_of_lt (mem_range.mp hlo))
          (Nat.le_mul_of_pos_right m (Nat.pos_of_ne_zero h))
      simp [ht]
    · intro ha
      obtain rfl := mem_singleton.mp ha
      exact mem_inter.mpr ⟨mem_range.mpr hm, mem_image.mpr ⟨0, mem_range.mpr hm, Nat.mul_zero m⟩⟩
  have h := card_union_add_card_inter (range m) ((range m).image (m * ·))
  rw [hinter, card_singleton, card_image_of_injective _ (mul_right_injective₀ hm.ne'),
    card_range] at h
  unfold crossDigits
  omega

/-- The low and high parts of a digit are both in the alphabet and add to that digit. -/
theorem crossDigits_mod_div {m r : ℕ} (hm : 0 < m) (hr : r < m ^ 2) :
    r % m ∈ crossDigits m ∧ m * (r / m) ∈ crossDigits m ∧ r % m + m * (r / m) = r := by
  have ht : r / m < m := (Nat.div_lt_iff_lt_mul hm).mpr (by simpa [sq] using hr)
  exact ⟨mem_union_left _ (mem_range.mpr (Nat.mod_lt _ hm)),
    mem_union_right _ (mem_image.mpr ⟨r / m, mem_range.mpr ht, rfl⟩), Nat.mod_add_div r m⟩

/-- Every digit is an ordinary sum of two digits of the alphabet. -/
theorem crossDigits_cover {m : ℕ} (hm : 0 < m) (r : ℕ) (hr : r < m ^ 2) :
    ∃ a ∈ crossDigits m, ∃ b ∈ crossDigits m, a + b = r := by
  obtain ⟨ha, hb, hab⟩ := crossDigits_mod_div hm hr
  exact ⟨_, ha, _, hb, hab⟩

/-- At a positive digit the quotient and remainder construction gives distinct summands. -/
theorem two_le_sumRep_crossDigits {m r : ℕ} (hm : 0 < m) (hr0 : 0 < r) (hr : r < m ^ 2) :
    2 ≤ sumRep (crossDigits m : Set ℕ) r := by
  obtain ⟨ha, hb, hab⟩ := crossDigits_mod_div hm hr
  have hne : r % m ≠ m * (r / m) := by
    intro he
    by_cases ht : r / m = 0
    · rw [ht, Nat.mul_zero] at he hab
      omega
    · have hhi := Nat.le_mul_of_pos_right m (Nat.pos_of_ne_zero ht)
      have hlo := Nat.mod_lt r hm
      omega
  rw [sumRep_def]
  apply one_lt_card.mpr
  refine ⟨(r % m, m * (r / m)), ?_, (m * (r / m), r % m), ?_, fun e => hne (congrArg Prod.fst e)⟩
  · simp [hab, ha, hb]
  · simp [Nat.add_comm (m * (r / m)), hab, ha, hb]

/-- All but the zero digit contribute at least `log 2` to the first block's log mean. -/
theorem log_two_mul_le_crossDigits_exponent {m : ℕ} (hm : 1 < m) :
    (1 - 1 / (m : ℝ) ^ 2) * Real.log 2 ≤
      digitLogExponent (m ^ 2) (crossDigits m) * Real.log ((m : ℝ) ^ 2) := by
  let q := m ^ 2
  have hq : 1 < q := one_lt_pow₀ hm (by decide)
  have hpos : 0 < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hzero : 0 ∈ range q := mem_range.mpr (by omega)
  let A := digitFamily q (crossDigits m)
  have hsub : (crossDigits m : Set ℕ) ⊆ A := by
    intro a ha
    exact Set.mem_iUnion.mpr ⟨1, by simpa [digitBlock] using ha⟩
  have hsum : ((q : ℝ) - 1) * Real.log 2 ≤ ∑ r ∈ range q, Real.log (sumRep A r) := calc
    _ = ∑ _r ∈ (range q).erase 0, Real.log 2 := by
      simp [card_erase_of_mem hzero, Nat.cast_sub (by omega : 1 ≤ q)]
    _ ≤ ∑ r ∈ (range q).erase 0, Real.log (sumRep A r) := by
      refine sum_le_sum fun r hr => Real.log_le_log (by norm_num) ?_
      obtain ⟨hr0, hlt⟩ := mem_erase.mp hr
      exact_mod_cast (two_le_sumRep_crossDigits (by omega : 0 < m) (Nat.pos_of_ne_zero hr0)
        (mem_range.mp hlt)).trans (sumRep_mono_set hsub r)
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
      intro r hr _
      apply Real.log_nonneg
      exact_mod_cast (one_le_sumRep_digit (crossDigits_cover (by omega : 0 < m))
        (mem_range.mp hr)).trans (sumRep_mono_set hsub r)
  have hexp := digitBlockLogMean_le_digitLogExponent_mul (crossDigits m) hq 1
  simp only [digitBlockLogMean, pow_one, Nat.cast_one, mul_one] at hexp
  simp only [← Nat.cast_pow]
  change (1 - 1 / (q : ℝ)) * Real.log 2 ≤ digitLogExponent q (crossDigits m) * Real.log q
  calc
    _ = (((q : ℝ) - 1) * Real.log 2) / q := by field_simp [hpos.ne']
    _ ≤ _ := (div_le_div_of_nonneg_right hsum hpos.le).trans hexp

/-- The cardinality `2m − 1 < 2m` gives a strict upper bound on the exponent. -/
theorem crossDigits_exponent_lt {m : ℕ} (hm : 1 < m) :
    digitLogExponent (m ^ 2) (crossDigits m) < Real.log 2 / Real.log m := by
  have hm0 : 0 < m := by omega
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm0
  have hlog : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
  have hcard := card_crossDigits hm0
  have hc : 0 < ((crossDigits m).card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcardlt : ((crossDigits m).card : ℝ) < 2 * m := by
    exact_mod_cast (by omega : (crossDigits m).card < 2 * m)
  have hlt := Real.log_lt_log hc hcardlt
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hm'.ne'] at hlt
  have hu := digitLogExponent_le_card (one_lt_pow₀ hm (by decide : (2 : ℕ) ≠ 0))
    (crossDigits_subset hm0) (crossDigits_cover hm0)
  simp only [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at hu
  have h := (le_div_iff₀ (by positivity)).mp hu
  apply (lt_div_iff₀ hlog).mpr
  linarith

/-- The positive typical exponents of these covering digit families tend to zero. -/
theorem tendsto_crossDigits_exponent :
    Tendsto (fun m : ℕ => digitLogExponent (m ^ 2) (crossDigits m)) atTop (𝓝 0) := by
  apply squeeze_zero'
    ((eventually_ge_atTop 2).mono fun m hm =>
      (digitLogExponent_mem_Icc _ (one_lt_pow₀ hm (by decide))).1)
    ((eventually_ge_atTop 2).mono fun m hm => (crossDigits_exponent_lt hm).le)
  exact (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop (Real.log 2)

/-- Every positive threshold admits a square-radix additive basis with a smaller positive
typical exponent. Its representation count reaches `n ^ ε` only on a set of density zero. -/
theorem exists_crossDigits_exponent_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, 1 < m ∧ 0 < digitLogExponent (m ^ 2) (crossDigits m) ∧
      digitLogExponent (m ^ 2) (crossDigits m) < ε ∧
      digitFamily (m ^ 2) (crossDigits m) + digitFamily (m ^ 2) (crossDigits m) = Set.univ ∧
      {n : ℕ | (n : ℝ) ^ ε ≤ (sumRep (digitFamily (m ^ 2) (crossDigits m)) n : ℝ)}.HasDensity 0 := by
  obtain ⟨m, hm, hlt⟩ := ((eventually_ge_atTop 2).and
    ((tendsto_order.mp tendsto_crossDigits_exponent).2 ε hε)).exists
  have hm0 : 0 < m := by omega
  have hq : 1 < m ^ 2 := one_lt_pow₀ hm (by decide)
  exact ⟨m, hm, digitLogExponent_pos hq (crossDigits_subset hm0) (crossDigits_cover hm0), hlt,
    digitFamily_add_self hq (crossDigits_cover hm0),
    hasDensity_zero_rpow_le_sumRep_digitFamily_of_digitLogExponent_lt hq (crossDigits_subset hm0)
      (crossDigits_cover hm0) hlt⟩

end ErdosSwarm.Erdos28Windows

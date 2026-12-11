import ErdosSwarm.Erdos28CrossDigits
import ErdosSwarm.Erdos28DigitExponentRegroup

/-!
# The leading constant for the square-radix digit exponent

For the alphabet of low digits and multiples of `m` in base `m²`, almost every
target digit admits exactly two ordered choices in either incoming carry state.
The other digits contribute at most `8 log (2m) / m` to the mean logarithm.
Together with the ordinary two-representation lower bound, this determines the
limit of the typical exponent multiplied by `log (m²)`.
-/

namespace ErdosSwarm.Erdos28Windows

open Filter Finset
open scoped Topology

/-- Digits near zero, multiples of `m`, and the successors of those multiples. -/
def crossCarryExceptions (m : ℕ) : Finset ℕ :=
  let H := (range m).image (m * ·)
  range (2 * m) ∪ H ∪ H.image (· + 1)

/-- At most `4m` digits are exceptional in base `m²`. -/
theorem card_crossCarryExceptions_le (m : ℕ) : (crossCarryExceptions m).card ≤ 4 * m := by
  let H := (range m).image (m * ·)
  have hH : H.card ≤ m := card_image_le.trans_eq (card_range m)
  calc
    (crossCarryExceptions m).card ≤ (range (2 * m) ∪ H).card + (H.image (· + 1)).card :=
      card_union_le _ _
    _ ≤ ((range (2 * m)).card + H.card) + H.card := add_le_add (card_union_le _ _) card_image_le
    _ ≤ 4 * m := by rw [card_range]; omega

/-- Above the largest sum of two low digits, a nonzero remainder modulo `m`
leaves precisely the two orders of the quotient–remainder representation. -/
theorem card_digitResiduePairs_crossDigits_eq_two {m r : ℕ} (hm : 0 < m) (hr : r < m ^ 2)
    (hfar : 2 * m ≤ r + 1) (hdiv : ¬ m ∣ r) :
    (digitResiduePairs (m ^ 2) (crossDigits m) r).card = 2 := by
  let lo := r % m
  let hi := m * (r / m)
  have mixed {a t : ℕ} (ha : a < m) (ht : t < m) (hs : (a + m * t) % (m ^ 2) = r) :
      (a, m * t) = (lo, hi) := by
    have hlt : a + m * t < m ^ 2 := calc
      a + m * t < m + m * t := Nat.add_lt_add_right ha _
      _ = m * (t + 1) := by ring
      _ ≤ m ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left _ ht
    rw [Nat.mod_eq_of_lt hlt] at hs
    apply Prod.ext
    · simp only [lo, ← hs, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
    · simp only [hi, ← hs, Nat.add_comm a, Nat.mul_add_div hm, Nat.div_eq_of_lt ha, Nat.add_zero]
  have hsub : digitResiduePairs (m ^ 2) (crossDigits m) r ⊆ {(lo, hi), (hi, lo)} := by
    rintro ⟨a, b⟩ hp
    obtain ⟨hab, hs⟩ := mem_filter.mp hp
    obtain ⟨ha, hb⟩ := mem_product.mp hab
    change (a + b) % (m ^ 2) = r at hs
    simp only [crossDigits, mem_union, mem_range, mem_image] at ha hb
    simp only [mem_insert, mem_singleton]
    rcases ha with ha | ⟨s, hslt, rfl⟩ <;> rcases hb with hb | ⟨t, htlt, rfl⟩
    · have hle := Nat.mod_le (a + b) (m ^ 2)
      omega
    · exact Or.inl (mixed ha htlt hs)
    · have he := mixed hb hslt (by rwa [Nat.add_comm])
      exact Or.inr (congrArg Prod.swap he)
    · exfalso
      apply hdiv
      rw [← hs, ← Nat.mul_add, sq, Nat.mul_mod_mul_left]
      exact Nat.dvd_mul_right _ _
  refine le_antisymm ((card_le_card hsub).trans card_le_two) ?_
  rw [card_digitResiduePairs_eq_add (crossDigits_subset hm) hr]
  exact (two_le_sumRep_crossDigits hm (by omega) hr).trans (Nat.le_add_right _ _)

/-- Away from the exceptional digits, either incoming carry has exactly two choices. -/
theorem carryDigitCount_crossDigits_eq_two {m r : ℕ} (hm : 1 < m) (hr : r < m ^ 2)
    (he : r ∉ crossCarryExceptions m) : carryDigitCount (m ^ 2) (crossDigits m) r = 2 := by
  let H := (range m).image (m * ·)
  change r ∉ range (2 * m) ∪ H ∪ H.image (· + 1) at he
  simp only [mem_union, mem_range, not_or] at he
  have hlarge : 2 * m ≤ r := le_of_not_gt he.1.1
  have hm0 : 0 < m := by omega
  have mem_high {s : ℕ} (hs : s < m ^ 2) (hd : m ∣ s) : s ∈ H := by
    obtain ⟨t, rfl⟩ := hd
    exact mem_image.mpr ⟨t, mem_range.mpr ((Nat.mul_lt_mul_left hm0).mp (by simpa [sq] using hs)), rfl⟩
  have hdiv : ¬ m ∣ r := fun h => he.1.2 (mem_high hr h)
  have hprev : ¬ m ∣ r - 1 := fun h =>
    he.2 (mem_image.mpr ⟨r - 1, mem_high (by omega) h, by omega⟩)
  have hwrap : (r + m ^ 2 - 1) % (m ^ 2) = r - 1 := by
    rw [show r + m ^ 2 - 1 = (r - 1) + m ^ 2 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  rw [carryDigitCount, hwrap, card_digitResiduePairs_crossDigits_eq_two hm0 hr (by omega) hdiv,
    card_digitResiduePairs_crossDigits_eq_two hm0 (by omega) (by omega) hprev, max_self]

private theorem carryDigitCount_crossDigits_le {m : ℕ} (hm : 0 < m) (r : ℕ) :
    carryDigitCount (m ^ 2) (crossDigits m) r ≤ (2 * m) ^ 2 := by
  have cap (s : ℕ) : (digitResiduePairs (m ^ 2) (crossDigits m) s).card ≤ (2 * m) ^ 2 := calc
    _ ≤ ((crossDigits m) ×ˢ (crossDigits m)).card := card_filter_le _ _
    _ ≤ (2 * m) ^ 2 := by
      rw [card_product, card_crossDigits hm, sq]
      exact Nat.mul_le_mul (Nat.sub_le ..) (Nat.sub_le ..)
  exact max_le (cap r) (cap _)

/-- A finite upper bound for the mean logarithm per digit of the square-radix family. -/
theorem crossDigits_exponent_mul_log_le {m : ℕ} (hm : 1 < m) :
    digitLogExponent (m ^ 2) (crossDigits m) * Real.log ((m : ℝ) ^ 2) ≤
      Real.log 2 + 8 * (Real.log (2 * m) / m) := by
  let q := m ^ 2
  let D := crossDigits m
  let E := crossCarryExceptions m
  let B := 2 * Real.log (2 * (m : ℝ))
  have hm0 : 0 < m := by omega
  have hmR : (1 : ℝ) < m := by exact_mod_cast hm
  have hB : 0 ≤ B := mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
  have hq : 1 < q := one_lt_pow₀ hm (by decide)
  have hlog : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  have hD : D ⊆ range q := crossDigits_subset hm0
  have hc := crossDigits_cover hm0
  have point (r : ℕ) (hr : r ∈ range q) :
      Real.log (carryDigitCount q D r) ≤ Real.log 2 + if r ∈ E then B else 0 := by
    by_cases he : r ∈ E
    · rw [if_pos he]
      calc
        _ ≤ Real.log ((2 * (m : ℝ)) ^ 2) := by
          apply Real.log_le_log
          · exact_mod_cast (zero_lt_one.trans_le (one_le_carryDigitCount hD hc (mem_range.mp hr)))
          · exact_mod_cast carryDigitCount_crossDigits_le hm0 r
        _ = B := by simp only [B, Real.log_pow, Nat.cast_ofNat]
        _ ≤ _ := le_add_of_nonneg_left (Real.log_nonneg (by norm_num))
    · rw [if_neg he, add_zero, carryDigitCount_crossDigits_eq_two hm (mem_range.mp hr) he]
      norm_num
  let F := (range q).filter (· ∈ E)
  have hF : F.card ≤ 4 * m :=
    (card_le_card (show F ⊆ E from fun _ hr => (mem_filter.mp hr).2)).trans
      (card_crossCarryExceptions_le m)
  have hsum : ∑ r ∈ range q, Real.log (carryDigitCount q D r) ≤
      (q : ℝ) * Real.log 2 + (4 * m) * B := calc
    _ ≤ ∑ r ∈ range q, (Real.log 2 + if r ∈ E then B else 0) := sum_le_sum point
    _ = (q : ℝ) * Real.log 2 + (F.card : ℝ) * B := by
      rw [sum_add_distrib, ← sum_filter]
      simp [F]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hF : (F.card : ℝ) ≤ 4 * m) hB)
  calc
    _ = digitLogExponent q D * Real.log q := by simp [q, D]
    _ ≤ (∑ r ∈ range q, Real.log (carryDigitCount q D r)) / q := by
      apply (le_div_iff₀ hlog).mp
      simpa only [div_div] using digitLogExponent_le_carry hq hD hc
    _ ≤ ((q : ℝ) * Real.log 2 + (4 * m) * B) / q :=
      div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)
    _ = _ := by
      dsimp only [q, B]
      rw [Nat.cast_pow]
      field_simp [(Nat.cast_pos.mpr hm0 : 0 < (m : ℝ)).ne']
      ring

/-- The typical logarithm per digit tends to the logarithm of two as the square radix grows. -/
theorem tendsto_crossDigits_exponent_mul_log :
    Tendsto (fun m : ℕ => digitLogExponent (m ^ 2) (crossDigits m) * Real.log ((m : ℝ) ^ 2))
      atTop (𝓝 (Real.log 2)) := by
  have hnat : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun m : ℕ => 1 / (m : ℝ) ^ 2) atTop (𝓝 0) :=
    ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp hnat).const_div_atTop 1
  have hlog : Tendsto (fun m : ℕ => Real.log m / m) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hnat
  have hdouble : Tendsto (fun m : ℕ => Real.log (2 * m) / m) atTop (𝓝 0) := by
    have hsum := (hnat.const_div_atTop (Real.log 2)).add hlog
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    simp only [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0)
      (Nat.cast_ne_zero.mpr (by omega : m ≠ 0)), add_div]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero, one_mul] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).mul_const (Real.log 2))
    (by simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds (x := Real.log 2)).add (hdouble.const_mul 8))
  · exact (eventually_ge_atTop 2).mono fun _ hm => log_two_mul_le_crossDigits_exponent hm
  · exact (eventually_ge_atTop 2).mono fun _ hm => crossDigits_exponent_mul_log_le hm

end ErdosSwarm.Erdos28Windows

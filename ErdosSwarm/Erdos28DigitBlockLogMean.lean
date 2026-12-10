import ErdosSwarm.Erdos28DigitLogMean
import ErdosSwarm.Erdos28DigitPolynomialGrowth

/-!
# Lower representation exponents from groups of radix digits

For a radix digit family with ordered representation count `R`, let `L(k)` be the mean
of `log R(n)` over `n < q^k`. If the ordinary digit sums cover the radix, then joining an
upper and a lower block gives `L(j) + L(k) ≤ L(j + k)`. A carry across the boundary gives
a strict gain for two digits whenever the digit alphabet admits a carry.

Grouping digits into words of length `b` presents the same family in radix `q^b`. The
one-digit log-mean density bound from `Erdos28DigitLogMean` thus holds for every exponent
below `L(b) / (b * log q)`.
-/

namespace ErdosSwarm.Erdos28Windows

open AdditiveCombinatorics Finset

/-- Split a word after its `j` low digits. -/
theorem digitBlock_add_length (q : ℕ) (D : Finset ℕ) (k j : ℕ) :
    digitBlock q D (k + j) =
      image₂ (fun t r => q ^ j * t + r) (digitBlock q D k) (digitBlock q D j) := by
  induction j with
  | zero => simp [digitBlock]
  | succ j ih =>
    ext n
    constructor
    · intro hn
      obtain ⟨x, hx, d, hd, rfl⟩ := mem_image₂.mp hn
      change x ∈ digitBlock q D (k + j) at hx
      rw [ih] at hx
      obtain ⟨t, ht, r, hr, rfl⟩ := mem_image₂.mp hx
      refine mem_image₂.mpr ⟨t, ht, q * r + d, mem_image₂_of_mem hr hd, ?_⟩
      rw [pow_succ]
      ring
    · intro hn
      obtain ⟨t, ht, x, hx, rfl⟩ := mem_image₂.mp hn
      obtain ⟨r, hr, d, hd, rfl⟩ := mem_image₂.mp hx
      have htr : q ^ j * t + r ∈ digitBlock q D (k + j) := by
        rw [ih]
        exact mem_image₂_of_mem ht hr
      refine mem_image₂.mpr ⟨_, htr, d, hd, ?_⟩
      rw [pow_succ]
      ring

/-- A word of `k` blocks of length `b` has `b * k` original digits. -/
theorem digitBlock_regroup (q : ℕ) (D : Finset ℕ) (b k : ℕ) :
    digitBlock (q ^ b) (digitBlock q D b) k = digitBlock q D (b * k) := by
  induction k with
  | zero => simp [digitBlock]
  | succ k ih => rw [digitBlock, ih, Nat.mul_succ, digitBlock_add_length]

/-- Leading zeros allow any finite word to be padded to a multiple of `b`. -/
theorem digitFamily_regroup {q b : ℕ} {D : Finset ℕ} (hb : 0 < b) (h0 : 0 ∈ D) :
    digitFamily (q ^ b) (digitBlock q D b) = digitFamily q D := by
  ext n
  constructor
  · intro hn
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hn
    exact Set.mem_iUnion.mpr ⟨b * k, digitBlock_regroup q D b k ▸ hk⟩
  · intro hn
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hn
    exact Set.mem_iUnion.mpr ⟨k, (digitBlock_regroup q D b k).symm ▸
      digitBlock_mono h0 (Nat.le_mul_of_pos_left k hb) hk⟩

/-- The mean logarithm of the ordered representation count below `q^k`. -/
noncomputable def digitBlockLogMean (q : ℕ) (D : Finset ℕ) (k : ℕ) : ℝ :=
  (∑ n ∈ range (q ^ k), Real.log (sumRep (digitFamily q D) n)) / (q : ℝ) ^ k

private theorem zero_mem_of_digit_cover {q : ℕ} {D : Finset ℕ} (hq : 0 < q)
    (hcover : ∀ r < q, ∃ a ∈ D, ∃ b ∈ D, a + b = r) : 0 ∈ D := by
  obtain ⟨a, ha, b, _, h⟩ := hcover 0 hq
  exact (show a = 0 by omega) ▸ ha

/-- View the length-`b` block as a single digit alphabet and apply the one-digit density
bound. All representations internal to a block enter its logarithmic mean. -/
theorem hasDensity_zero_sumRep_digitFamily_le_rpow_of_block_log_mean
    {q b : ℕ} {D : Finset ℕ} {α : ℝ} (hq : 1 < q) (hD : D ⊆ range q)
    (hcover : ∀ r < q, ∃ a ∈ D, ∃ d ∈ D, a + d = r) (hb : 0 < b) (hα : 0 ≤ α)
    (hgap : α * b * Real.log q < digitBlockLogMean q D b) :
    {n : ℕ | (sumRep (digitFamily q D) n : ℝ) ≤ (n : ℝ) ^ α}.HasDensity 0 := by
  have hq0 : 0 < q := by omega
  have h0 := zero_mem_of_digit_cover hq0 hcover
  rw [← digitFamily_regroup (q := q) hb h0]
  apply hasDensity_zero_sumRep_digitFamily_le_rpow_of_log_mean (one_lt_pow₀ hq hb.ne')
    (digitBlock_subset_range hD b) (exists_add_digitBlock hq0 hcover b) hα
  have hpos : 0 < (q : ℝ) ^ b := pow_pos (Nat.cast_pos.mpr hq0) _
  have h := (lt_div_iff₀ hpos).mp hgap
  simp only [Nat.cast_pow, Real.log_pow]
  calc
    _ = (α * b * Real.log q) * (q : ℝ) ^ b := by ring
    _ < _ := h
    _ = _ := sum_congr rfl fun r hr => congrArg (fun x : ℕ => Real.log x)
      (sumRep_digitFamily_eq_block_of_lt hq0 h0 (mem_range.mp hr))

/-- The finite carry recurrence also holds in the infinite family. -/
theorem sumRep_digitFamily_add_mul_eq_carry {q : ℕ} {D : Finset ℕ}
    (hq : 1 < q) (hD : D ⊆ range q) (h0 : 0 ∈ D) {r : ℕ} (hr : r < q) (t : ℕ) :
    sumRep (digitFamily q D) (r + q * t) =
      sumRep (D : Set ℕ) r * sumRep (digitFamily q D) t +
      (if t = 0 then 0 else sumRep (D : Set ℕ) (q + r) * sumRep (digitFamily q D) (t - 1)) := by
  have hq0 : 0 < q := by omega
  have ht : t < q ^ t := Nat.lt_pow_self hq
  have hlt : q * t + r < q ^ (t + 1) := calc
    q * t + r < q * t + q := Nat.add_lt_add_left hr _
    _ = q * (t + 1) := (Nat.mul_succ q t).symm
    _ ≤ q * q ^ t := Nat.mul_le_mul_left q ht
    _ = q ^ (t + 1) := (pow_succ' q t).symm
  rw [add_comm r, sumRep_digitFamily_eq_block_of_lt hq0 h0 hlt,
    sumRep_digitBlock_succ_eq hq0 hD _ _ _ hr, ← sumRep_digitFamily_eq_block_of_lt hq0 h0 ht,
    ← sumRep_digitFamily_eq_block_of_lt hq0 h0 ((Nat.sub_le t 1).trans_lt ht)]

private theorem sumRep_digitFamily_zero (q : ℕ) (D : Finset ℕ) (hq : 0 < q) (h0 : 0 ∈ D) :
    sumRep (digitFamily q D) 0 = 1 := by
  rw [sumRep_digitFamily_eq_block_of_lt (k := 0) hq h0 (by simp), ← cnt_eq_sumRep]
  rfl

/-- Independent representations of two adjacent blocks concatenate to representations
of the target with both blocks. -/
theorem mul_sumRep_digitFamily_le_append {q : ℕ} {D : Finset ℕ} (hq : 1 < q)
    (hD : D ⊆ range q) (h0 : 0 ∈ D) (j t : ℕ) {r : ℕ} (hr : r < q ^ j) :
    sumRep (digitFamily q D) r * sumRep (digitFamily q D) t ≤
      sumRep (digitFamily q D) (r + q ^ j * t) := by
  have hq0 : 0 < q := by omega
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have : r = 0 := by simpa using hr
    simp only [this, sumRep_digitFamily_zero q D hq0 h0, pow_zero, one_mul, zero_add, le_refl]
  · have h0B : 0 ∈ digitBlock q D j :=
      digitBlock_mono h0 (Nat.zero_le j) (by simp [digitBlock])
    have h := sumRep_digitFamily_add_mul_eq_carry (one_lt_pow₀ hq hj.ne')
      (digitBlock_subset_range hD j) h0B hr t
    rw [digitFamily_regroup hj h0, ← sumRep_digitFamily_eq_block_of_lt hq0 h0 hr] at h
    rw [h]
    exact Nat.le_add_right _ _

private theorem block_log_mean_gap (q : ℕ) (D : Finset ℕ) (hq : 0 < q) (j k : ℕ) :
    (digitBlockLogMean q D (j + k) - digitBlockLogMean q D j - digitBlockLogMean q D k) *
        (q : ℝ) ^ (j + k) =
      ∑ t ∈ range (q ^ k), ∑ r ∈ range (q ^ j),
        (Real.log (sumRep (digitFamily q D) (r + q ^ j * t)) -
          Real.log (sumRep (digitFamily q D) r) - Real.log (sumRep (digitFamily q D) t)) := by
  have hN : q ^ (j + k) = q ^ k * q ^ j := by rw [add_comm j k, pow_add]
  have hq' : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
  simp only [digitBlockLogMean, hN, sum_range_mul_radix, sum_sub_distrib, sum_const,
    card_range, nsmul_eq_mul, Nat.cast_pow, ← mul_sum, pow_add]
  field_simp

private theorem sumRep_digitFamily_pos_of_cover {q : ℕ} {D : Finset ℕ} (hq : 1 < q)
    (hcover : ∀ r < q, ∃ a ∈ D, ∃ b ∈ D, a + b = r) (n : ℕ) :
    0 < (sumRep (digitFamily q D) n : ℝ) := by
  have hq0 : 0 < q := by omega
  have hn : n < q ^ n := Nat.lt_pow_self hq
  rw [sumRep_digitFamily_eq_block_of_lt hq0 (zero_mem_of_digit_cover hq0 hcover) hn]
  exact Nat.cast_pos.mpr (one_le_sumRep_digitBlock hq0 hcover hn)

private theorem log_append_gap_nonneg {q : ℕ} {D : Finset ℕ} (hq : 1 < q)
    (hD : D ⊆ range q) (hcover : ∀ r < q, ∃ a ∈ D, ∃ b ∈ D, a + b = r)
    (j t : ℕ) {r : ℕ} (hr : r < q ^ j) :
    0 ≤ Real.log (sumRep (digitFamily q D) (r + q ^ j * t)) -
      Real.log (sumRep (digitFamily q D) r) - Real.log (sumRep (digitFamily q D) t) := by
  have hq0 : 0 < q := by omega
  have h0 := zero_mem_of_digit_cover hq0 hcover
  have hpos := sumRep_digitFamily_pos_of_cover hq hcover
  have h := Real.log_le_log (y := (sumRep (digitFamily q D) (r + q ^ j * t) : ℝ))
    (mul_pos (hpos r) (hpos t))
    (by exact_mod_cast mul_sumRep_digitFamily_le_append hq hD h0 j t hr)
  rw [Real.log_mul (hpos r).ne' (hpos t).ne'] at h
  linarith

/-- The mean log representation count is superadditive in the word length. -/
theorem digitBlockLogMean_superadditive {q : ℕ} {D : Finset ℕ} (hq : 1 < q)
    (hD : D ⊆ range q) (hcover : ∀ r < q, ∃ a ∈ D, ∃ b ∈ D, a + b = r) (j k : ℕ) :
    digitBlockLogMean q D j + digitBlockLogMean q D k ≤ digitBlockLogMean q D (j + k) := by
  have hq0 : 0 < q := by omega
  have hpos : 0 < (q : ℝ) ^ (j + k) := pow_pos (Nat.cast_pos.mpr hq0) _
  have h : 0 ≤ (digitBlockLogMean q D (j + k) - digitBlockLogMean q D j -
      digitBlockLogMean q D k) * (q : ℝ) ^ (j + k) := by
    rw [block_log_mean_gap q D hq0]
    exact sum_nonneg fun t _ => sum_nonneg fun r hr =>
      log_append_gap_nonneg hq hD hcover j t (mem_range.mp hr)
  have := (mul_nonneg_iff_of_pos_right hpos).mp h
  linarith

/-- If some pair of digits produces a carry, two-digit words already improve the
one-digit lower exponent. -/
theorem two_mul_digitBlockLogMean_one_lt_two_of_carry {q : ℕ} {D : Finset ℕ}
    (hq : 1 < q) (hD : D ⊆ range q) (hcover : ∀ r < q, ∃ a ∈ D, ∃ b ∈ D, a + b = r)
    (hcarry : ∃ a ∈ D, ∃ b ∈ D, q ≤ a + b) :
    2 * digitBlockLogMean q D 1 < digitBlockLogMean q D 2 := by
  obtain ⟨a, ha, b, hb, hab⟩ := hcarry
  have hq0 : 0 < q := by omega
  have h0 := zero_mem_of_digit_cover hq0 hcover
  let r := a + b - q
  have hr : r < q := by
    have := mem_range.mp (hD ha)
    have := mem_range.mp (hD hb)
    dsimp [r]
    omega
  have hcar : 0 < sumRep (D : Set ℕ) (q + r) := by
    apply Nat.pos_of_ne_zero
    intro hz
    exact (Erdos28.sumRep_eq_zero_iff_not_mem_add _ _).mp hz
      ⟨a, ha, b, hb, by dsimp [r]; omega⟩
  have hlow : sumRep (digitFamily q D) r = sumRep (D : Set ℕ) r := by
    simpa [digitBlock, -sumRep_def] using
      sumRep_digitFamily_eq_block_of_lt (k := 1) hq0 h0 (by simpa using hr)
  have hcounts : sumRep (digitFamily q D) r * sumRep (digitFamily q D) 1 <
      sumRep (digitFamily q D) (r + q * 1) := by
    rw [sumRep_digitFamily_add_mul_eq_carry hq hD h0 hr, hlow]
    simpa only [one_ne_zero, if_false, Nat.sub_self, sumRep_digitFamily_zero q D hq0 h0,
      mul_one] using Nat.lt_add_of_pos_right hcar
  let f (n : ℕ) := Real.log (sumRep (digitFamily q D) n)
  let gap (t u : ℕ) := f (u + q * t) - f u - f t
  have hnonneg (t u : ℕ) (hu : u ∈ range q) : 0 ≤ gap t u := by
    simpa only [gap, f, pow_one] using
      log_append_gap_nonneg hq hD hcover 1 t (by simpa using mem_range.mp hu)
  have hstrict : 0 < gap 1 r := by
    have hp := sumRep_digitFamily_pos_of_cover hq hcover
    have h := Real.log_lt_log (y := (sumRep (digitFamily q D) (r + q * 1) : ℝ))
      (mul_pos (hp r) (hp 1)) (by exact_mod_cast hcounts)
    rw [Real.log_mul (hp r).ne' (hp 1).ne'] at h
    dsimp only [gap, f]
    linarith
  have hsum : 0 < ∑ t ∈ range q, ∑ u ∈ range q, gap t u :=
    sum_pos' (fun t _ => sum_nonneg (hnonneg t))
      ⟨1, mem_range.mpr hq, sum_pos' (hnonneg 1) ⟨r, mem_range.mpr hr, hstrict⟩⟩
  have hid := block_log_mean_gap q D hq0 1 1
  simp only [pow_one] at hid
  have h := hsum.trans_eq hid.symm
  have := (mul_pos_iff_of_pos_right (pow_pos (Nat.cast_pos.mpr hq0 : (0 : ℝ) < q) _)).mp h
  linarith

end ErdosSwarm.Erdos28Windows

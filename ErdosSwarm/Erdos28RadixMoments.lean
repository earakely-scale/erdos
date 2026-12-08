import ErdosSwarm.Erdos28Radix

/-!
# Ordered representation counts for the base-four Cantor set

Two digits in `{0,1}` add without carrying in base four. A sum digit of
`0,1,2,3` admits respectively one, two, one, or zero ordered choices.
The product of those counts determines the representation function, and
summing its positive powers over a block of four gives the prefix moments.
-/

namespace ErdosSwarm.Erdos28

open AdditiveCombinatorics Finset

private def digitPairs (d : ℕ) : Finset (ℕ × ℕ) :=
  ((range 2) ×ˢ (range 2)).filter fun p => p.1 + p.2 = d

private theorem mem_digitPairs {x y d : ℕ} :
    (x, y) ∈ digitPairs d ↔ (x < 2 ∧ y < 2) ∧ x + y = d := by
  simp [digitPairs]

private theorem card_digitPairs {d : ℕ} (hd : d < 4) :
    (digitPairs d).card = if d = 3 then 0 else if d = 1 then 2 else 1 := by
  obtain rfl | rfl | rfl | rfl : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  all_goals decide

/-- Splitting each summand into its quotient and residue gives a bijection
with a representation of the quotient and an ordered pair of low digits. -/
private theorem sumRep_radixCantor_append (q d : ℕ) (hd : d < 4) :
    sumRep radixCantor (4 * q + d) =
      sumRep radixCantor q * (if d = 3 then 0 else if d = 1 then 2 else 1) := by
  classical
  let reps (n : ℕ) := (antidiagonal n).filter
    (fun p : ℕ × ℕ => p.1 ∈ radixCantor ∧ p.2 ∈ radixCantor)
  have mem_reps {n x y : ℕ} :
      (x, y) ∈ reps n ↔ x + y = n ∧ x ∈ radixCantor ∧ y ∈ radixCantor := by
    simp [reps]
  rw [sumRep_def, sumRep_def, ← card_digitPairs hd, ← card_product]
  change (reps (4 * q + d)).card = (reps q ×ˢ digitPairs d).card
  refine card_bij' (fun p _ => ((p.1 / 4, p.2 / 4), (p.1 % 4, p.2 % 4)))
    (fun p _ => (4 * p.1.1 + p.2.1, 4 * p.1.2 + p.2.2)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hab
    obtain ⟨hs, ha, hb⟩ := mem_reps.mp hab
    obtain ⟨ha₀, ha'⟩ := (mem_baseFourDigitsLT_iff_mod_div (b := 2) (by decide)).mp ha
    obtain ⟨hb₀, hb'⟩ := (mem_baseFourDigitsLT_iff_mod_div (b := 2) (by decide)).mp hb
    exact mem_product.mpr ⟨mem_reps.mpr ⟨by omega, ha', hb'⟩,
      mem_digitPairs.mpr ⟨⟨ha₀, hb₀⟩, by omega⟩⟩
  · rintro ⟨⟨a, b⟩, ⟨i, j⟩⟩ hp
    obtain ⟨hp, hij⟩ := mem_product.mp hp
    obtain ⟨hs, ha, hb⟩ := mem_reps.mp hp
    obtain ⟨⟨hi, hj⟩, hij⟩ := mem_digitPairs.mp hij
    change (4 * a + i, 4 * b + j) ∈ reps (4 * q + d)
    exact mem_reps.mpr ⟨by omega,
      (four_mul_add_mem_baseFourDigitsLT (by decide) (by omega)).mpr ⟨hi, ha⟩,
      (four_mul_add_mem_baseFourDigitsLT (by decide) (by omega)).mpr ⟨hj, hb⟩⟩
  · rintro ⟨a, b⟩ _
    exact Prod.ext (Nat.div_add_mod a 4) (Nat.div_add_mod b 4)
  · rintro ⟨⟨a, b⟩, ⟨i, j⟩⟩ hp
    obtain ⟨⟨hi, hj⟩, _⟩ := mem_digitPairs.mp (mem_product.mp hp).2
    apply Prod.ext <;> apply Prod.ext <;> dsimp <;> omega

private theorem sumRep_radixCantor_zero : sumRep radixCantor 0 = 1 := by
  classical
  simp [radixCantor, baseFourDigitsLT, filter_singleton]

/-- A digit 3 prevents a representation. Each digit 1 independently chooses
which summand receives it, while digits 0 and 2 force both summand digits. -/
theorem sumRep_radixCantor_eq_digits (n : ℕ) :
    sumRep radixCantor n =
      if 3 ∈ Nat.digits 4 n then 0 else 2 ^ (Nat.digits 4 n).count 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain rfl | hn := Nat.eq_zero_or_pos n
    · simpa using sumRep_radixCantor_zero
    · have hs := sumRep_radixCantor_append (n / 4) (n % 4) (Nat.mod_lt _ (by decide))
      rw [Nat.div_add_mod] at hs
      rw [hs, ih (n / 4) (Nat.div_lt_self hn (by decide)),
        Nat.digits_eq_cons_digits_div (by decide) hn.ne']
      by_cases h₃ : 3 ∈ Nat.digits 4 (n / 4)
      · simp [h₃]
      · by_cases hd₃ : n % 4 = 3
        · simp [hd₃]
        · by_cases hd₁ : n % 4 = 1
          · simp [hd₁, h₃, pow_succ]
          · simp [hd₃, Ne.symm hd₃, hd₁, h₃]

/-- Each complete block of four multiplies the contribution of its quotient
to the positive `p`-th moment by `1^p + 2^p + 1^p + 0^p`. -/
theorem sum_pow_sumRep_radixCantor_four_mul (p N : ℕ) (hp : 0 < p) :
    ∑ n ∈ range (4 * N), (sumRep radixCantor n) ^ p =
      (2 + 2 ^ p) * ∑ n ∈ range N, (sumRep radixCantor n) ^ p := by
  have block (q : ℕ) : ∑ d ∈ range 4, (sumRep radixCantor (4 * q + d)) ^ p =
      (2 + 2 ^ p) * (sumRep radixCantor q) ^ p := by
    calc
      _ = ∑ d ∈ range 4, (sumRep radixCantor q *
            (if d = 3 then 0 else if d = 1 then 2 else 1)) ^ p := by
        exact sum_congr rfl fun d hd =>
          congrArg (· ^ p) (sumRep_radixCantor_append q d (mem_range.mp hd))
      _ = _ := by
        simp [sum_range_succ, mul_pow, zero_pow hp.ne', -sumRep_def]
        ring
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, sum_range_add, ih, block, sum_range_succ, Nat.mul_add]

/-- Exact positive moments on the prefix of all padded base-four strings of length `k`. -/
theorem sum_pow_sumRep_radixCantor_pow_four (p k : ℕ) (hp : 0 < p) :
    ∑ n ∈ range (4 ^ k), (sumRep radixCantor n) ^ p = (2 + 2 ^ p) ^ k := by
  induction k with
  | zero => simp [-sumRep_def, sumRep_radixCantor_zero]
  | succ k ih => rw [pow_succ' (4 : ℕ), sum_pow_sumRep_radixCantor_four_mul p _ hp, ih, pow_succ']

/-- The doubled prefix starts with the two counts `r(0) = 1` and `r(1) = 2`,
and its first moment quadruples at every further digit. -/
theorem sum_sumRep_radixCantor_two_mul_pow_four (k : ℕ) :
    ∑ n ∈ range (2 * 4 ^ k), sumRep radixCantor n = 3 * 4 ^ k := by
  induction k with
  | zero => norm_num [sum_range_succ, sumRep_radixCantor_eq_digits, -sumRep_def]
  | succ k ih =>
    have hs := sum_pow_sumRep_radixCantor_four_mul 1 (2 * 4 ^ k) (by decide)
    simp only [pow_one] at hs
    rw [show (2 : ℕ) * 4 ^ (k + 1) = 4 * (2 * 4 ^ k) by rw [pow_succ]; omega,
      hs, ih, pow_succ]
    ring

end ErdosSwarm.Erdos28

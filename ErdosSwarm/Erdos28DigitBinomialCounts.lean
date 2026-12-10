import ErdosSwarm.Erdos28DigitSmallCounts

/-!
# A binomial bound for small positive representation counts in radix blocks

Write `E_k(B)` for the number of targets with between one and `B` ordered
representations as a sum of two length-`k` numbers with digits in `D`
(`digitSmallTargets`). The accepted carry recurrence gives
`E_(k+1)(B) ≤ |D| E_k(B) + 2q E_k(B / 2)`.

If `B < 2^(l+1)`, then `B / 2 < 2^l`, and the cap falls below one after `l + 1`
halvings. Iterating the recurrence and collecting the branches by the number `j`
of halvings with Pascal's rule gives
`E_k(B) ≤ ∑_{j ≤ l} C(k, j) (2q)^j |D|^(k-j)`; terms with `j > k` vanish.
For cap one (`l = 0`) this is `E_k(1) ≤ |D|^k`.
Zero need not belong to `D`.
-/

namespace ErdosSwarm.Erdos28Windows

open AdditiveCombinatorics Finset

/-- The binomial majorant `∑_{j ≤ l} C(k, j) x^j y^(k-j)`. -/
def digitBinomialMajorant (x y k l : ℕ) : ℕ :=
  ∑ j ∈ range (l + 1), k.choose j * x ^ j * y ^ (k - j)

/-- A term with exponent `k + 1 - j` is `y` times the term with exponent `k - j`,
also when `j > k`, where the binomial coefficient vanishes. -/
private theorem choose_mul_pow_succ_sub (k j x y : ℕ) :
    k.choose j * x ^ j * y ^ (k + 1 - j) = y * (k.choose j * x ^ j * y ^ (k - j)) := by
  rcases le_or_gt j k with h | h
  · rw [Nat.sub_add_comm h, pow_succ]
    ring
  · rw [Nat.choose_eq_zero_of_lt h]
    simp

theorem digitBinomialMajorant_zero_right (x y k : ℕ) :
    digitBinomialMajorant x y k 0 = y ^ k := by
  simp [digitBinomialMajorant]

theorem digitBinomialMajorant_zero_left (x y l : ℕ) :
    digitBinomialMajorant x y 0 l = 1 := by
  rw [digitBinomialMajorant, sum_range_succ']
  simp

/-- Cap level zero: only the term `j = 0` remains. -/
theorem digitBinomialMajorant_succ_zero (x y k : ℕ) :
    digitBinomialMajorant x y (k + 1) 0 = y * digitBinomialMajorant x y k 0 := by
  simp [digitBinomialMajorant, pow_succ, mul_comm]

/-- Pascal's rule for the majorant. -/
theorem digitBinomialMajorant_succ_succ (x y k l : ℕ) :
    digitBinomialMajorant x y (k + 1) (l + 1) =
      y * digitBinomialMajorant x y k (l + 1) + x * digitBinomialMajorant x y k l := by
  have hy : y * digitBinomialMajorant x y k (l + 1) =
      ∑ j ∈ range (l + 1), k.choose (j + 1) * x ^ (j + 1) * y ^ (k - j) + y ^ (k + 1) := by
    rw [digitBinomialMajorant, mul_sum]
    simp_rw [← choose_mul_pow_succ_sub]
    rw [sum_range_succ']
    simp
  have hx : x * digitBinomialMajorant x y k l =
      ∑ j ∈ range (l + 1), k.choose j * x ^ (j + 1) * y ^ (k - j) := by
    rw [digitBinomialMajorant, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    ring
  rw [hy, hx, digitBinomialMajorant, sum_range_succ']
  simp only [Nat.choose_succ_succ', add_mul, sum_add_distrib, Nat.choose_zero_right, pow_zero,
    Nat.sub_zero, Nat.add_sub_add_right]
  ring

/-- With the empty block (`k = 0`) only the target zero is represented. -/
theorem card_digitSmallTargets_zero_le_one (q : ℕ) (D : Finset ℕ) (B : ℕ) :
    (digitSmallTargets q D 0 B).card ≤ 1 := by
  have hsub : digitSmallTargets q D 0 B ⊆ {0} := by
    intro n hn
    by_contra h
    have hne : n ≠ 0 := by simpa using h
    have hpos := (mem_filter.mp hn).2.1
    simp [digitBlock, cnt, filter_singleton, hne] at hpos
  exact (card_le_card hsub).trans_eq (card_singleton _)

/-- **Binomial bound.** If `B < 2^(l+1)`, the number of targets with between one and
`B` ordered representations by the length-`k` block is at most
`∑_{j ≤ l} C(k, j) (2q)^j |D|^(k-j)`. -/
theorem card_digitSmallTargets_le_sum_choose {q : ℕ} {D : Finset ℕ}
    (hq : 2 ≤ q) (hD : D ⊆ range q) {k B l : ℕ} (hB : B < 2 ^ (l + 1)) :
    (digitSmallTargets q D k B).card ≤
      ∑ j ∈ range (l + 1), k.choose j * (2 * q) ^ j * D.card ^ (k - j) := by
  change _ ≤ digitBinomialMajorant (2 * q) D.card k l
  induction k generalizing B l with
  | zero =>
    rw [digitBinomialMajorant_zero_left]
    exact card_digitSmallTargets_zero_le_one q D B
  | succ k ih =>
    refine (card_digitSmallTargets_succ_le (by omega) hD k B).trans ?_
    cases l with
    | zero =>
      have hB2 : B / 2 = 0 := by
        rw [zero_add, pow_one] at hB
        omega
      rw [hB2, digitSmallTargets_cap_zero, card_empty, mul_zero, add_zero,
        digitBinomialMajorant_succ_zero]
      exact Nat.mul_le_mul_left _ (ih hB)
    | succ l =>
      have hB2 : B / 2 < 2 ^ (l + 1) := by
        rw [pow_succ] at hB
        omega
      rw [digitBinomialMajorant_succ_succ]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (ih hB)) (Nat.mul_le_mul_left _ (ih hB2))

/-- **Cap one.** At most `|D|^k` targets have exactly one ordered representation. -/
theorem card_digitSmallTargets_one_le {q : ℕ} {D : Finset ℕ}
    (hq : 2 ≤ q) (hD : D ⊆ range q) (k : ℕ) :
    (digitSmallTargets q D k 1).card ≤ D.card ^ k := by
  have h := card_digitSmallTargets_le_sum_choose (k := k) hq hD (B := 1) (l := 0) (by norm_num)
  simpa using h

end ErdosSwarm.Erdos28Windows

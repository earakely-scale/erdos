import ErdosSwarm.Erdos28BaseFiveSmallCounts

/-!
# The range of ordered representation counts for the base-five digits `{0, 1, 3}`

The ordinary count takes every positive value congruent to 0, 1 or 2 modulo 4
at arbitrarily large targets. The two carry coordinates avoid residue 3, and
at least one coordinate is even. To realize the allowed values, read the digit
1 followed by copies of 2 from low to high. A final high digit 3 turns the
resulting even counts into all the odd counts starting at 5 in residue class 1.
-/

namespace ErdosSwarm.Erdos28Windows

open AdditiveCombinatorics Finset

private def allowedResidues (p : ℕ × ℕ) : Prop :=
  p.1 % 4 ≠ 3 ∧ p.2 % 4 ≠ 3 ∧ (p.1 % 4 ≠ 1 ∨ p.2 % 4 ≠ 1)

private theorem allowedResidues_step {r : ℕ} (hr : r < 5) (p : ℕ × ℕ)
    (hp : allowedResidues p) : allowedResidues (baseFiveStep r p) := by
  obtain ⟨a, b⟩ := p
  interval_cases r <;> simp only [allowedResidues, baseFiveStep] at * <;> omega

private theorem allowedResidues_pair {k n : ℕ} (hn : n < 5 ^ k) :
    allowedResidues (baseFivePair k n) := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    rw [this, baseFivePair_zero]
    simp [allowedResidues]
  | succ k ih =>
    have hpow : 0 < 5 ^ k := by positivity
    have hlow := Nat.mod_lt n hpow
    have hdigit : n / 5 ^ k < 5 := (Nat.div_lt_iff_lt_mul hpow).2 (by
      simpa [pow_succ', Nat.mul_comm] using hn)
    rw [← Nat.mod_add_div n (5 ^ k), baseFivePair_succ hlow hdigit]
    exact allowedResidues_step hdigit _ (ih hlow)

private theorem count_eq_fst {k n : ℕ} (hn : n < 5 ^ k) :
    sumRep (digitFamily 5 {0, 1, 3}) n = (baseFivePair k n).1 :=
  sumRep_digitFamily_eq_block_of_lt (by decide) (by decide) hn

/-- Reading the low digit 1 and then `j` digits 2 realizes the carry pair
`(2j + 2, 1)`. -/
private theorem exists_even_pair (j : ℕ) :
    ∃ k n : ℕ, n < 5 ^ k ∧ baseFivePair k n = (2 * j + 2, 1) := by
  induction j with
  | zero =>
    refine ⟨1, 1, by decide, ?_⟩
    simpa [baseFivePair_zero, baseFiveStep] using
      (baseFivePair_succ (k := 0) (n := 0) (r := 1) (by decide) (by decide))
  | succ j ih =>
    obtain ⟨k, n, hn, hpair⟩ := ih
    refine ⟨k + 1, n + 5 ^ k * 2, ?_, ?_⟩
    · rw [pow_succ]
      omega
    · rw [baseFivePair_succ hn (by decide), hpair]
      simp [baseFiveStep, Nat.mul_succ]

/-- The range of the ordered representation function consists of all positive
integers in the three residue classes 0, 1 and 2 modulo 4. -/
theorem exists_sumRep_baseFive_eq_iff (m : ℕ) :
    (∃ n, sumRep (digitFamily 5 {0, 1, 3}) n = m) ↔ 0 < m ∧ m % 4 ≠ 3 := by
  constructor
  · rintro ⟨n, rfl⟩
    have hn : n < 5 ^ n := Nat.lt_pow_self (by decide)
    rw [count_eq_fst hn]
    exact ⟨one_le_sumRep_digitBlock (by decide : 0 < 5) (by decide) hn, (allowedResidues_pair hn).1⟩
  · rintro ⟨hpos, hmod⟩
    by_cases hone : m = 1
    · refine ⟨0, ?_⟩
      rw [count_eq_fst (k := 0) (by decide), baseFivePair_zero, hone]
    by_cases heven : m % 2 = 0
    · obtain ⟨k, n, hn, hpair⟩ := exists_even_pair (m / 2 - 1)
      refine ⟨n, ?_⟩
      rw [count_eq_fst hn, hpair]
      dsimp
      omega
    · obtain ⟨k, n, hn, hpair⟩ := exists_even_pair (m / 4 - 1)
      have htarget : n + 5 ^ k * 3 < 5 ^ (k + 1) := by rw [pow_succ]; omega
      refine ⟨n + 5 ^ k * 3, ?_⟩
      rw [count_eq_fst htarget, baseFivePair_succ hn (by decide), hpair]
      simp only [baseFiveStep]
      omega

/-- Appending a low digit 2 preserves the representation count. The digit sum 2
comes only from `1 + 1`, and the digit sum 7 has no representations. -/
theorem sumRep_baseFive_two_add_five_mul (n : ℕ) :
    sumRep (digitFamily 5 {0, 1, 3}) (2 + 5 * n) = sumRep (digitFamily 5 {0, 1, 3}) n := by
  rw [sumRep_digitFamily_add_mul_eq_carry (by decide) (by decide) (by decide) (by decide),
    ← cnt_eq_sumRep, ← cnt_eq_sumRep]
  have h2 : cnt {0, 1, 3} 2 = 1 := by decide
  have h7 : cnt {0, 1, 3} (5 + 2) = 0 := by decide
  simp [h2, h7]

/-- Each attained value occurs at arbitrarily large targets. -/
theorem unbounded_sumRep_baseFive_eq_iff (m : ℕ) :
    (∀ N : ℕ, ∃ n ≥ N, sumRep (digitFamily 5 {0, 1, 3}) n = m) ↔
      0 < m ∧ m % 4 ≠ 3 := by
  rw [← exists_sumRep_baseFive_eq_iff]
  constructor
  · intro h
    obtain ⟨n, _, hn⟩ := h 0
    exact ⟨n, hn⟩
  · intro h N
    induction N with
    | zero =>
      obtain ⟨n, hn⟩ := h
      exact ⟨n, Nat.zero_le _, hn⟩
    | succ N ih =>
      obtain ⟨n, hn, heq⟩ := ih
      exact ⟨2 + 5 * n, by omega, (sumRep_baseFive_two_add_five_mul n).trans heq⟩

/-- Increasing a cap from `4t + 2` to `4t + 3` adds no targets at any block length. -/
theorem baseFiveSmallCount_four_mul_add_three (k t : ℕ) :
    baseFiveSmallCount k (4 * t + 3) = baseFiveSmallCount k (4 * t + 2) := by
  unfold baseFiveSmallCount
  congr 1
  apply filter_congr
  intro n _
  have h := ((exists_sumRep_baseFive_eq_iff _).1 ⟨n, rfl⟩).2
  omega

end ErdosSwarm.Erdos28Windows

import ErdosSwarm.Erdos28BaseFiveSmallCounts

/-!
# No target has exactly three representations: base-five digits `{0, 1, 3}` (Erdős #28)

Let `F = digitFamily 5 {0, 1, 3}` and let `R(n) = sumRep F n` count ordered pairs. For
`n < 5^k` the column `(a, c) = baseFivePair k n` starts at `(1, 0)` and moves by the five
transitions `baseFiveStep`. The invariant `0 < a`, `a ≠ 3`, `a = 1 → c = 0` holds at `(1, 0)`
and survives every transition:
* from `a = 1, c = 0` the five digits give `a ∈ {1, 2}`;
* from `a ≥ 2` the digits `1, 3, 4` give `a ≥ 4`, the digit `0` keeps `a`, and the digit `2`
  gives `a + 2c`, which is `a ≠ 3` for `c = 0` and at least `4` otherwise.

Since `R(n) = a`, no `n` has exactly three representations (`sumRep_baseFive_ne_three`).
So the counts at caps three and two agree, and `E_k(3) + 1 = (k + 2) 2^k`
(`baseFiveSmallCount_three`, `baseFiveSmallCount_three_add_one`). This is the cap-three
statement of the fixed-cap note `experiments/erdos28/fixed_cap_counts/README.md`.
-/

namespace ErdosSwarm.Erdos28Windows

open AdditiveCombinatorics Finset

/-- The column invariant: the ordinary count is positive, is never `3`, and equals `1` only
with zero overflow. -/
def CapThreeInv (p : ℕ × ℕ) : Prop :=
  0 < p.1 ∧ p.1 ≠ 3 ∧ (p.1 = 1 → p.2 = 0)

/-- Every transition keeps the invariant. -/
theorem capThreeInv_step {p : ℕ × ℕ} (hp : CapThreeInv p) {r : ℕ} (hr : r < 5) :
    CapThreeInv (baseFiveStep r p) := by
  obtain ⟨a, c⟩ := p
  obtain ⟨h0, h3, h1⟩ := hp
  simp only at h0 h3 h1
  rcases Nat.lt_or_ge a 2 with ha | ha
  · obtain rfl : a = 1 := by omega
    obtain rfl := h1 rfl
    interval_cases r <;> simp [CapThreeInv, baseFiveStep]
  · interval_cases r <;> simp only [CapThreeInv, baseFiveStep] <;> omega

/-- The invariant holds for every column `baseFivePair k n` with `n < 5^k`. -/
theorem capThreeInv_baseFivePair : ∀ {k n : ℕ}, n < 5 ^ k → CapThreeInv (baseFivePair k n)
  | 0, n, hn => by
    obtain rfl : n = 0 := by simpa using hn
    rw [baseFivePair_zero]
    simp [CapThreeInv]
  | k + 1, n, hn => by
    have hk : 0 < 5 ^ k := by positivity
    have hlo : n % 5 ^ k < 5 ^ k := Nat.mod_lt _ hk
    have hr : n / 5 ^ k < 5 := by
      rw [Nat.div_lt_iff_lt_mul hk]
      rw [pow_succ] at hn
      linarith
    have hstep := baseFivePair_succ hlo hr
    rw [Nat.mod_add_div] at hstep
    rw [hstep]
    exact capThreeInv_step (capThreeInv_baseFivePair hlo) hr

/-- The ordinary count of a column is never `3`. -/
theorem baseFivePair_fst_ne_three {k n : ℕ} (hn : n < 5 ^ k) : (baseFivePair k n).1 ≠ 3 :=
  (capThreeInv_baseFivePair hn).2.1

/-- No natural number is a sum of two numbers with base-five digits in `{0, 1, 3}` in exactly
three ordered ways. -/
theorem sumRep_baseFive_ne_three (n : ℕ) : sumRep (digitFamily 5 {0, 1, 3}) n ≠ 3 := by
  have hn : n < 5 ^ n := Nat.lt_pow_self (by norm_num)
  rw [sumRep_digitFamily_eq_block_of_lt (by decide : 0 < 5) (by decide) hn]
  exact baseFivePair_fst_ne_three hn

/-- The counts at caps three and two agree. -/
theorem baseFiveSmallCount_three (k : ℕ) : baseFiveSmallCount k 3 = baseFiveSmallCount k 2 := by
  unfold baseFiveSmallCount
  congr 1
  apply filter_congr
  intro n _
  have := sumRep_baseFive_ne_three n
  omega

/-- Exactly `(k + 2) 2^k - 1` targets below `5^k` have at most three ordered representations. -/
theorem baseFiveSmallCount_three_add_one (k : ℕ) :
    baseFiveSmallCount k 3 + 1 = (k + 2) * 2 ^ k := by
  rw [baseFiveSmallCount_three, baseFiveSmallCount_two]

end ErdosSwarm.Erdos28Windows

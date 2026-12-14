import FormalConjectures.ErdosProblems.«406»

/-!
# Erdős Problem 406 for powers `2 ^ k` with `k ≤ 10000`

FC's `Erdos406.erdos_406` (`research open`, `FormalConjectures/ErdosProblems/406.lean:35`) asks
whether only finitely many powers of 2 have only the base-3 digits `0, 1`. Its
`erdos_406.variants.one_two` (`research open`, line 43) says `2 ^ 15` is the largest power of 2
with only the digits `1, 2`. This file proves both statements with the set cut at `2 ^ 10000`.
These are bounded partial results, so there is no Results entry.

* `hasDigit d f n` walks the lowest `f` base-3 digits of `n`. `mem_digits_of_hasDigit` shows
  that a hit is a real element of `Nat.digits 3 n`.
* `P01`, `P12`: the per-exponent tests. `check01` and `check12` are one `decide +kernel` each
  over `k = 0, …, 10000` (via `checkRange` and its soundness lemma `of_checkRange`). In that
  range the first forbidden digit always sits within the lowest 40 digits (at most position 21
  for a `2`, 31 for a `0`; `experiments/erdos406/small/scan.py`).
* `digits_subset_zero_one_iff`, `digits_subset_one_two_iff`: the per-exponent classification.
* `erdos_406_inter`: FC's set `∩ Set.Iic (2 ^ 10000) = {1, 4, 256}`.
* `one_two_inter`, `erdos_406_one_two_inter`: the `{1, 2}` set `∩ Set.Iic (2 ^ 10000)` is
  `{1, 2, 4, 8, 16, 2 ^ 15}`, and `2 ^ 15` is its greatest element.
-/

namespace ErdosSwarm.Erdos406Small

/-- `hasDigit d f n`: walking up the lowest `f` base-3 digits of `n`, while the remaining part
is positive, one of them equals `d`. -/
def hasDigit (d : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, n => n != 0 && (n % 3 == d || hasDigit d f (n / 3))

/-- If `n / 3 ^ j` is positive and `≡ d (mod 3)`, then `d` is a base-3 digit of `n`. -/
theorem mem_digits_of_div {n j d : ℕ} (hpos : 0 < n / 3 ^ j) (hd : n / 3 ^ j % 3 = d) :
    d ∈ Nat.digits 3 n := by
  have hlen : j < (Nat.digits 3 n).length := by
    rw [Nat.lt_digits_length_iff (by norm_num)]
    exact (Nat.le_div_iff_mul_le (by positivity)).1 hpos |>.trans' (by simp)
  have hget := Nat.getD_digits n j (b := 3) (by norm_num)
  rw [List.getD_eq_getElem _ _ hlen, hd] at hget
  rw [← hget]
  exact List.getElem_mem hlen

/-- `hasDigit` is sound: it finds a real base-3 digit of `n`. -/
theorem mem_digits_of_hasDigit {d : ℕ} : ∀ (f n : ℕ), hasDigit d f n = true →
    d ∈ Nat.digits 3 n
  | 0, n, h => by simp [hasDigit] at h
  | f + 1, n, h => by
    simp only [hasDigit, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨hn, h | h⟩ := h
    · exact mem_digits_of_div (j := 0) (by simpa using Nat.pos_of_ne_zero hn) (by simpa using h)
    · have := mem_digits_of_hasDigit f (n / 3) h
      rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hn)]
      exact List.mem_cons_of_mem _ this

/-- `checkRange P n a`: every `k` in `[a, a + n)` satisfies `P`. -/
def checkRange (P : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, a => P a && checkRange P n (a + 1)

theorem of_checkRange {P : ℕ → Bool} : ∀ (n a : ℕ), checkRange P n a = true →
    ∀ k, a ≤ k → k < a + n → P k = true
  | 0, a, _, k, h1, h2 => by omega
  | n + 1, a, h, k, h1, h2 => by
    simp only [checkRange, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact h.1
    · exact of_checkRange n (a + 1) h.2 k h1 (by omega)

/-- The `{0, 1}` test for `2 ^ k`: `k ∈ {0, 2, 8}`, or `2 ^ k` has a base-3 digit `2`. -/
def P01 (k : ℕ) : Bool := k == 0 || k == 2 || k == 8 || hasDigit 2 40 (2 ^ k)

/-- The `{1, 2}` test for `2 ^ k`: `k ∈ {0, 1, 2, 3, 4, 15}`, or `2 ^ k` has a base-3 digit `0`. -/
def P12 (k : ℕ) : Bool :=
  k == 0 || k == 1 || k == 2 || k == 3 || k == 4 || k == 15 || hasDigit 0 40 (2 ^ k)

/-- The kernel check for `P01`, `k = 0, …, 10000`. -/
theorem check01 : checkRange P01 10001 0 = true := by decide +kernel

/-- The kernel check for `P12`, `k = 0, …, 10000`. -/
theorem check12 : checkRange P12 10001 0 = true := by decide +kernel

/-- For `k ≤ 10000`, `2 ^ k` has only the base-3 digits `0, 1` exactly when `k ∈ {0, 2, 8}`. -/
theorem digits_subset_zero_one_iff {k : ℕ} (hk : k ≤ 10000) :
    Nat.digits 3 (2 ^ k) ⊆ [0, 1] ↔ k = 0 ∨ k = 2 ∨ k = 8 := by
  constructor
  · intro h
    have hP := of_checkRange 10001 0 check01 k (Nat.zero_le _) (by omega)
    simp only [P01, Bool.or_eq_true, beq_iff_eq] at hP
    rcases hP with ((h0 | h0) | h0) | h0
    · exact Or.inl h0
    · exact Or.inr (Or.inl h0)
    · exact Or.inr (Or.inr h0)
    · have := h (mem_digits_of_hasDigit _ _ h0)
      simp at this
  · rintro (rfl | rfl | rfl) <;> norm_num

/-- For `k ≤ 10000`, `2 ^ k` has only the base-3 digits `1, 2` exactly when
`k ∈ {0, 1, 2, 3, 4, 15}`. -/
theorem digits_subset_one_two_iff {k : ℕ} (hk : k ≤ 10000) :
    Nat.digits 3 (2 ^ k) ⊆ [1, 2] ↔ k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 15 := by
  constructor
  · intro h
    have hP := of_checkRange 10001 0 check12 k (Nat.zero_le _) (by omega)
    simp only [P12, Bool.or_eq_true, beq_iff_eq] at hP
    rcases hP with (((((h0 | h0) | h0) | h0) | h0) | h0) | h0
    · exact Or.inl h0
    · exact Or.inr (Or.inl h0)
    · exact Or.inr (Or.inr (Or.inl h0))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h0)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h0))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h0))))
    · have := h (mem_digits_of_hasDigit _ _ h0)
      simp at this
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num

theorem pow_le_iff {k N : ℕ} : 2 ^ k ≤ 2 ^ N ↔ k ≤ N :=
  Nat.pow_le_pow_iff_right (by norm_num)

/-- `2 ^ j` with `j ≤ 10000` lies in FC's set cut at `2 ^ 10000`, once its digits are in `S`. -/
theorem mem_of_pow {S : List ℕ} {j : ℕ} (hj : j ≤ 10000) (h : Nat.digits 3 (2 ^ j) ⊆ S) :
    2 ^ j ∈ {n | n.isPowerOfTwo ∧ Nat.digits 3 n ⊆ S} ∩ Set.Iic (2 ^ 10000) :=
  ⟨⟨⟨j, rfl⟩, h⟩, pow_le_iff.2 hj⟩

/-- FC's `erdos_406` set, cut at `2 ^ 10000`, is `{1, 4, 256}`. -/
theorem erdos_406_inter :
    {n | n.isPowerOfTwo ∧ Nat.digits 3 n ⊆ [0, 1]} ∩ Set.Iic (2 ^ 10000) = {1, 4, 256} := by
  ext n
  constructor
  · rintro ⟨⟨⟨k, rfl⟩, h⟩, hle⟩
    rcases (digits_subset_zero_one_iff (pow_le_iff.1 hle)).1 h with rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl)
    · exact mem_of_pow (j := 0) (by norm_num) (by norm_num)
    · exact mem_of_pow (j := 2) (by norm_num) (by norm_num)
    · exact mem_of_pow (j := 8) (by norm_num) (by norm_num)

/-- FC's `erdos_406.variants.one_two` set, cut at `2 ^ 10000`, is `{1, 2, 4, 8, 16, 2 ^ 15}`. -/
theorem one_two_inter :
    {n | n.isPowerOfTwo ∧ Nat.digits 3 n ⊆ [1, 2]} ∩ Set.Iic (2 ^ 10000) =
      {1, 2, 4, 8, 16, 2 ^ 15} := by
  ext n
  constructor
  · rintro ⟨⟨⟨k, rfl⟩, h⟩, hle⟩
    rcases (digits_subset_one_two_iff (pow_le_iff.1 hle)).1 h with
      rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact mem_of_pow (j := 0) (by norm_num) (by norm_num)
    · exact mem_of_pow (j := 1) (by norm_num) (by norm_num)
    · exact mem_of_pow (j := 2) (by norm_num) (by norm_num)
    · exact mem_of_pow (j := 3) (by norm_num) (by norm_num)
    · exact mem_of_pow (j := 4) (by norm_num) (by norm_num)
    · exact mem_of_pow (j := 15) (by norm_num) (by norm_num)

/-- FC's `erdos_406.variants.one_two` with the set cut at `2 ^ 10000`: `2 ^ 15` is the greatest. -/
theorem erdos_406_one_two_inter :
    IsGreatest ({n | n.isPowerOfTwo ∧ Nat.digits 3 n ⊆ [1, 2]} ∩ Set.Iic (2 ^ 10000))
      (2 ^ 15) := by
  rw [one_two_inter]
  refine ⟨by simp, ?_⟩
  rintro n (rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num

end ErdosSwarm.Erdos406Small

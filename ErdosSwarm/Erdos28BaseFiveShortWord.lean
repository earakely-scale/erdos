import ErdosSwarm.Erdos28BaseFiveModuli
import Mathlib.Data.Nat.Log

/-!
# Short words forcing divisibility in the base-five example for Erdős #28

In the carry table for the digits `{0, 1, 3}`, a digit 2 adds twice the overflow
to the ordinary count, and a digit 0 doubles the overflow. Reading the bits of
`j` from low to high thus adds `2 * j` times the initial overflow.

For `m ≥ 2` this constructs a word of exactly `2 * Nat.log 2 (m - 1) + 4`
digits that clears the overflow and forces the ordinary count to be divisible
by `m`. Conversely, growing a positive multiple of `m` from the initial pair
`(1, 0)` requires at least enough digits for `3 ^ length ≥ m`.
The target encoded by the short word has exactly `8 * m` ordered representations.
-/

namespace ErdosSwarm.Erdos28Windows

private def binaryAddWord : ℕ → ℕ → List ℕ
  | 0, _ => []
  | s + 1, j => (if j % 2 = 0 then [0] else [2, 0]) ++ binaryAddWord s (j / 2)

private theorem length_binaryAddWord_le (s j : ℕ) : (binaryAddWord s j).length ≤ 2 * s := by
  induction s generalizing j with
  | zero => simp [binaryAddWord]
  | succ s ih =>
    have h := ih (j / 2)
    simp only [binaryAddWord, List.length_append]
    split <;> simp only [List.length_cons, List.length_nil] <;> omega

private theorem lt_five_of_mem_binaryAddWord {s j r : ℕ} (hr : r ∈ binaryAddWord s j) :
    r < 5 := by
  induction s generalizing j with
  | zero => simp [binaryAddWord] at hr
  | succ s ih =>
    rw [binaryAddWord, List.mem_append] at hr
    rcases hr with hr | hr
    · split at hr <;> simp at hr <;> omega
    · exact ih hr

private theorem foldl_binaryAddWord {s j : ℕ} (hj : j < 2 ^ s) (a b : ℕ) :
    (binaryAddWord s j).foldl (fun p r => baseFiveStep r p) (a, b) =
      (a + 2 * j * b, 2 ^ s * b) := by
  induction s generalizing j a b with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [binaryAddWord, this]
  | succ s ih =>
    have hhalf : j / 2 < 2 ^ s := by rw [pow_succ] at hj; omega
    simp only [binaryAddWord, List.foldl_append]
    by_cases hbit : j % 2 = 0
    · rw [if_pos hbit]
      change (binaryAddWord s (j / 2)).foldl _ (a, 2 * b) = _
      rw [ih hhalf]
      conv_rhs => rw [show j = 2 * (j / 2) by omega, pow_succ]
      congr 1 <;> ring
    · rw [if_neg hbit]
      change (binaryAddWord s (j / 2)).foldl _ (a + 2 * b, 2 * b) = _
      rw [ih hhalf]
      conv_rhs => rw [show j = 2 * (j / 2) + 1 by omega, pow_succ]
      congr 1 <;> ring

/-- A low-to-high word forcing modulus `m ≥ 2`. Zeros above the last digit 4
give a common width for moduli with the same binary logarithm. -/
def baseFiveShortWord (m : ℕ) : List ℕ :=
  let s := Nat.log 2 (m - 1)
  let bits := binaryAddWord s (m - 1 - 2 ^ s)
  [3, 1] ++ bits ++ [0, 4] ++ List.replicate (2 * s - bits.length) 0

/-- The width is twice the floor of the binary logarithm of `m - 1`, plus four. -/
theorem length_baseFiveShortWord (m : ℕ) :
    (baseFiveShortWord m).length = 2 * Nat.log 2 (m - 1) + 4 := by
  have h := length_binaryAddWord_le (Nat.log 2 (m - 1)) (m - 1 - 2 ^ Nat.log 2 (m - 1))
  simp only [baseFiveShortWord, List.length_append, List.length_cons, List.length_nil,
    List.length_replicate]
  omega

/-- All entries of the short word are valid base-five digits. -/
theorem lt_five_of_mem_baseFiveShortWord {m r : ℕ} (hr : r ∈ baseFiveShortWord m) : r < 5 := by
  simp only [baseFiveShortWord, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, List.mem_replicate] at hr
  rcases hr with ((hr | hr) | hr) | hr
  · omega
  · exact lt_five_of_mem_binaryAddWord hr
  · omega
  · omega

/-- Once the overflow is zero, any number of higher zero digits preserves the carry pair. -/
theorem foldl_zeros_of_no_overflow (k a : ℕ) :
    (List.replicate k 0).foldl (fun p r => baseFiveStep r p) (a, 0) = (a, 0) := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [List.replicate_succ, baseFiveStep] using ih

/-- The short word multiplies the count after the first reset by exactly `4 * m`. -/
theorem foldl_baseFiveShortWord {m : ℕ} (hm : 2 ≤ m) (a b : ℕ) :
    (baseFiveShortWord m).foldl (fun p r => baseFiveStep r p) (a, b) =
      (4 * m * (2 * a + b), 0) := by
  let s := Nat.log 2 (m - 1)
  let j := m - 1 - 2 ^ s
  let c := 2 * a + b
  have hlo : 2 ^ s ≤ m - 1 := Nat.pow_log_le_self 2 (by omega)
  have hhi : m - 1 < 2 ^ (s + 1) := Nat.lt_pow_succ_log_self (by decide) _
  have hj : j < 2 ^ s := by
    dsimp only [j]
    rw [pow_succ] at hhi
    omega
  have hsum : 1 + j + 2 ^ s = m := by dsimp only [j]; omega
  simp only [baseFiveShortWord, List.foldl_append, List.foldl_cons, List.foldl_nil]
  change (List.replicate _ 0).foldl _ (baseFiveStep 4 (baseFiveStep 0
    ((binaryAddWord s j).foldl _ (2 * c, c)))) = _
  rw [foldl_binaryAddWord hj]
  change (List.replicate _ 0).foldl _ (2 * (2 * c + 2 * j * c) + 2 * (2 * (2 ^ s * c)), 0) = _
  rw [foldl_zeros_of_no_overflow]
  calc
    _ = (4 * (1 + j + 2 ^ s) * c, 0) := by
      congr 1
      ring
    _ = _ := by rw [hsum]

/-- A block containing the forcing word has polynomial radix in the modulus. -/
theorem pow_length_baseFiveShortWord_le {m : ℕ} (hm : 2 ≤ m) :
    5 ^ (baseFiveShortWord m).length ≤ 625 * (m - 1) ^ 5 := by
  let s := Nat.log 2 (m - 1)
  have hs : 2 ^ s ≤ m - 1 := Nat.pow_log_le_self 2 (by omega)
  rw [length_baseFiveShortWord]
  calc
    5 ^ (2 * s + 4) = 625 * 25 ^ s := by
      rw [pow_add, pow_mul]
      exact Nat.mul_comm _ _
    _ ≤ 625 * 32 ^ s := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ = 625 * (2 ^ s) ^ 5 := by rw [← pow_mul, Nat.mul_comm s 5, pow_mul]; rfl
    _ ≤ 625 * (m - 1) ^ 5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _)

/-- The integer encoded by the word has exactly `8 * m` ordered representations
by two integers with base-five digits in `{0, 1, 3}`. -/
theorem sumRep_baseFiveShortWord {m : ℕ} (hm : 2 ≤ m) :
    AdditiveCombinatorics.sumRep (digitFamily 5 {0, 1, 3})
      (Nat.ofDigits 5 (baseFiveShortWord m)) = 8 * m := by
  let w := baseFiveShortWord m
  have hw : ∀ r ∈ w, r < 5 := fun _ => lt_five_of_mem_baseFiveShortWord
  have h := baseFivePair_append_word w hw (k := 0) (n := 0) (by decide)
  simp only [Nat.zero_add, pow_zero, one_mul, baseFivePair_zero] at h
  rw [sumRep_digitFamily_eq_block_of_lt (by decide) (by decide)
    (Nat.ofDigits_lt_base_pow_length (by decide : 1 < 5) hw)]
  change (baseFivePair w.length (Nat.ofDigits 5 w)).1 = 8 * m
  rw [h, foldl_baseFiveShortWord hm]
  simp
  ring

private theorem sum_baseFiveStep_le (p : ℕ × ℕ) (r : ℕ) :
    (baseFiveStep r p).1 + (baseFiveStep r p).2 ≤ 3 * (p.1 + p.2) := by
  obtain ⟨a, b⟩ := p
  by_cases hr : r < 4
  · interval_cases r <;> simp only [baseFiveStep] <;> omega
  · obtain ⟨d, rfl⟩ : ∃ d, r = d + 4 := ⟨r - 4, by omega⟩
    simp only [baseFiveStep]
    omega

private theorem sum_foldl_baseFiveStep_le (w : List ℕ) (p : ℕ × ℕ) :
    let q := w.foldl (fun q r => baseFiveStep r q) p
    q.1 + q.2 ≤ 3 ^ w.length * (p.1 + p.2) := by
  induction w generalizing p with
  | nil => simp
  | cons r w ih =>
    calc
      _ ≤ 3 ^ w.length * ((baseFiveStep r p).1 + (baseFiveStep r p).2) := ih _
      _ ≤ 3 ^ w.length * (3 * (p.1 + p.2)) :=
        Nat.mul_le_mul_left _ (sum_baseFiveStep_le p r)
      _ = _ := by rw [List.length_cons, pow_succ, Nat.mul_assoc]

/-- Any word realizing a positive multiple of `m` from the initial carry pair
has logarithmic length in `m`. -/
theorem le_three_pow_length_of_dvd_baseFiveFold (w : List ℕ) {m : ℕ}
    (hpos : 0 < (w.foldl (fun p r => baseFiveStep r p) (1, 0)).1)
    (hdvd : m ∣ (w.foldl (fun p r => baseFiveStep r p) (1, 0)).1) :
    m ≤ 3 ^ w.length := by
  have h := sum_foldl_baseFiveStep_le w (1, 0)
  simp only [Nat.add_zero, Nat.mul_one] at h
  exact (Nat.le_of_dvd hpos hdvd).trans ((Nat.le_add_right _ _).trans h)

end ErdosSwarm.Erdos28Windows

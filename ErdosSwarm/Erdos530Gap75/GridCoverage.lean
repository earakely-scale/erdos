import Mathlib.Data.Nat.Bitwise

/-!
# Coverage of the rectangles in the 74/75 certificate

A bit at position `513 * i + k` represents the centre `i` at overlap length `i + k`.
For each allocation row, a single bitwise inclusion checks the entire diagonal strip
against the union of the row's rectangles. The lemmas below recover a rectangle
containing any given point of the strip from this integer check.
-/

namespace ErdosSwarm.Erdos530Gap75.GridCoverage75

private def intervalBits (first past : ℕ) : ℕ :=
  (2 ^ (past - first) - 1) <<< first

private theorem intervalBits_spec (first past n : ℕ) :
    (intervalBits first past).testBit n = true ↔ first ≤ n ∧ n < past := by
  simp only [intervalBits, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
  omega

private def rangeBits (f : ℕ → ℕ) (count : ℕ) : ℕ :=
  Nat.rec 0 (fun i acc => acc ||| f i) count

private theorem rangeBits_spec (f : ℕ → ℕ) (count bit : ℕ) :
    (rangeBits f count).testBit bit = true ↔ ∃ r < count, (f r).testBit bit = true := by
  induction count with
  | zero => simp [rangeBits]
  | succ n ih =>
    change ((rangeBits f n) ||| f n).testBit bit = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨r, hr, h⟩ | h)
      · exact ⟨r, by omega, h⟩
      · exact ⟨n, by omega, h⟩
    · rintro ⟨r, hr, h⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr) with hlt | rfl
      · exact Or.inl ⟨r, hlt, h⟩
      · exact Or.inr h

/-- The square grid has 513 columns. Clipping the last column prevents a bit from
spilling into another row, even for rectangles extending beyond the grid. -/
def rectBits (a b c d : ℕ) : ℕ :=
  rangeBits (fun r =>
    let start := 513 * (a + r)
    intervalBits (start + c) (start + min (d + 1) 513)) (b + 1 - a)

theorem rectBits_spec {a b c d i k : ℕ} (hk : k ≤ 512) :
    (rectBits a b c d).testBit (513 * i + k) = true ↔
      a ≤ i ∧ i ≤ b ∧ c ≤ k ∧ k ≤ d := by
  simp only [rectBits, rangeBits_spec, intervalBits_spec]
  constructor
  · rintro ⟨r, hr, hlo, hhi⟩
    have : a + r = i := by omega
    omega
  · rintro ⟨ha, hb, hc, hd⟩
    exact ⟨i - a, by omega, by omega, by omega⟩

/-- The bit mask of a list of entries, each of which can itself be a group of rectangles. -/
def unionBits {α : Type*} (f : α → ℕ) (xs : List α) : ℕ :=
  xs.foldr (fun x acc => f x ||| acc) 0

theorem unionBits_spec {α : Type*} (f : α → ℕ) (xs : List α) (bit : ℕ) :
    (unionBits f xs).testBit bit = true ↔ ∃ x ∈ xs, (f x).testBit bit = true := by
  induction xs with
  | nil => simp [unionBits]
  | cons x xs ih =>
    change (f x ||| unionBits f xs).testBit bit = true ↔ _
    simp [ih]

private def stripBits (lo hi : ℕ) : ℕ :=
  rangeBits (fun i => intervalBits (513 * i + (lo - i)) (513 * i + (hi + 1 - i))) (hi + 1)

/-- Every bit required by the overlap interval is set in the union. -/
def covers (lo hi mask : ℕ) : Bool :=
  let strip := stripBits lo hi
  (mask &&& strip) == strip

theorem covers_cell {lo hi mask i k : ℕ} (h : covers lo hi mask = true)
    (hlo : lo ≤ i + k) (hhi : i + k ≤ hi) : mask.testBit (513 * i + k) = true := by
  have hs : (stripBits lo hi).testBit (513 * i + k) = true := by
    rw [stripBits, rangeBits_spec]
    exact ⟨i, by omega, (intervalBits_spec _ _ _).2 ⟨by omega, by omega⟩⟩
  have heq : mask &&& stripBits lo hi = stripBits lo hi := eq_of_beq h
  have hb := congrArg (fun m : ℕ => m.testBit (513 * i + k)) heq
  simpa only [Nat.testBit_and, hs, Bool.and_true] using hb

end ErdosSwarm.Erdos530Gap75.GridCoverage75

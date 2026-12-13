import ErdosSwarm.Erdos28BaseFiveShortWord

/-!
# Equal-width base-five words for Erdős #28

For each `1 ≤ m ≤ C`, pad the short word for `2 * m` to the width of the
short word for `2 * C`. The short word clears the overflow, so the high
zeros preserve its output even when the incoming overflow is positive.
The encoded targets have distinct ordered representation counts `16 * m`.
-/

namespace ErdosSwarm.Erdos28Windows

open AdditiveCombinatorics

/-- The common width for indices from one through `C`. -/
def baseFiveRelativeWidth (C : ℕ) : ℕ :=
  2 * Nat.log 2 (2 * C - 1) + 4

/-- The short word for `2 * m`, padded at its high end to the common width. -/
def baseFiveRelativeWord (C m : ℕ) : List ℕ :=
  let w := baseFiveShortWord (2 * m)
  w ++ List.replicate (baseFiveRelativeWidth C - w.length) 0

theorem length_baseFiveRelativeWord {C m : ℕ} (hm : m ≤ C) :
    (baseFiveRelativeWord C m).length = baseFiveRelativeWidth C := by
  simp only [baseFiveRelativeWord, List.length_append, List.length_replicate]
  apply Nat.add_sub_of_le
  rw [length_baseFiveShortWord, baseFiveRelativeWidth]
  have hlog := Nat.log_mono_right (b := 2) (show 2 * m - 1 ≤ 2 * C - 1 by omega)
  omega

theorem lt_five_of_mem_baseFiveRelativeWord {C m r : ℕ} (hr : r ∈ baseFiveRelativeWord C m) :
    r < 5 := by
  rcases List.mem_append.mp hr with hr | hr
  · exact lt_five_of_mem_baseFiveShortWord hr
  · rw [List.eq_of_mem_replicate hr]
    decide

/-- Every block applies the same linear form to the incoming pair, scaled by `8 * m`. -/
theorem foldl_baseFiveRelativeWord (C : ℕ) {m : ℕ} (hm : 1 ≤ m) (a b : ℕ) :
    (baseFiveRelativeWord C m).foldl (fun p r => baseFiveStep r p) (a, b) =
      (8 * m * (2 * a + b), 0) := by
  rw [baseFiveRelativeWord, List.foldl_append, foldl_baseFiveShortWord (m := 2 * m) (by omega),
    foldl_zeros_of_no_overflow, ← Nat.mul_assoc 4 2 m]

/-- The encoded target has exactly `16 * m` ordered representations. -/
theorem sumRep_baseFiveRelativeWord (C : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    sumRep (digitFamily 5 {0, 1, 3}) (Nat.ofDigits 5 (baseFiveRelativeWord C m)) = 16 * m := by
  rw [baseFiveRelativeWord, Nat.ofDigits_append_replicate_zero,
    sumRep_baseFiveShortWord (m := 2 * m) (by omega), ← Nat.mul_assoc]

/-- The representation count recovers the index of each encoded block. -/
theorem injOn_ofDigits_baseFiveRelativeWord (C : ℕ) :
    Set.InjOn (fun m => Nat.ofDigits 5 (baseFiveRelativeWord C m)) (Set.Icc 1 C) := by
  intro m hm n hn heq
  have hcount := congrArg (sumRep (digitFamily 5 {0, 1, 3})) heq
  rw [sumRep_baseFiveRelativeWord C hm.1, sumRep_baseFiveRelativeWord C hn.1] at hcount
  omega

end ErdosSwarm.Erdos28Windows

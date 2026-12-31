import ErdosSwarm.Erdos30MinLength
import ErdosSwarm.Erdos30Translate
import ErdosSwarm.Erdos30NineMarks

/-!
# Spans of consecutive elements of an infinite Sidon set (Erdős Problems 30 and 39)

`minLength k` is the least `N` such that `[1, N]` contains a Sidon set with `k` elements. The
`k + 1` elements of an infinite Sidon set from the `n`th to the `(n + k)`th lie in a window whose
length is their span plus one, since the window includes both endpoints. That length is therefore
at least `minLength (k + 1)`. For nine elements, `minLength 9 = 45` gives a span of at least `44`.

Both statements are consequences of existing results: `lt_h_nth_sub_nth`, `minLength_le_iff` and
the finite table `isLeast_le_h_table`. They do not bear on the open question of either problem.
-/

namespace ErdosSwarm.Erdos30

/-- The window from the `n`th to the `(n + k)`th element of an infinite Sidon set, endpoints
included, is at least as long as the shortest interval containing `k + 1` Sidon marks. -/
theorem minLength_le_nth_sub_nth_add_one {A : Set ℕ} (hA : IsSidon A) (hi : A.Infinite)
    (n k : ℕ) :
    minLength (k + 1) ≤ Nat.nth (· ∈ A) (n + k) - Nat.nth (· ∈ A) n + 1 :=
  minLength_le_iff.2 (Nat.succ_le_of_lt (lt_h_nth_sub_nth hA hi n k))

/-- Nine consecutive elements of an infinite Sidon set span a distance of at least `44`. -/
theorem fortyFour_le_nth_add_eight_sub_nth {A : Set ℕ} (hA : IsSidon A) (hi : A.Infinite)
    (n : ℕ) :
    44 ≤ Nat.nth (· ∈ A) (n + 8) - Nat.nth (· ∈ A) n := by
  have h9 : minLength 9 = 45 := (isLeast_le_h_table (9, 45) (by simp)).csInf_eq
  have hspan := minLength_le_nth_sub_nth_add_one hA hi n 8
  rw [h9] at hspan
  exact Nat.le_of_succ_le_succ hspan

end ErdosSwarm.Erdos30

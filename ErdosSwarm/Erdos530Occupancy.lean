import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith

/-!
# Window occupancy in the full-rows argument for Erdős problem 530

These lemmas formalize the finite arithmetic in “Counting the surplus” in
`experiments/erdos530/lower-middle-energy2/full-rows/NOTES.md`.
Theorems 1 and 2 of that note remain paper proofs. The occupancy identity also appears in the
proof of “Progression-sensitive compression” in the October 2026 sidon-palomar report.
-/

namespace ErdosSwarm.Erdos530Occupancy

/-- The surplus of a window with `v` hits is `C(v - 1, 2)`, including zero for an empty window. -/
def surplus (v : ℕ) : ℕ := (v - 1).choose 2

/-- Subtracting pairs from hits and adding the surplus counts an occupied window exactly once. -/
theorem occupancy_identity (v : ℕ) :
    (if 0 < v then 1 else 0 : ℤ) = v - v.choose 2 + surplus v := by
  cases v with
  | zero => decide
  | succ n =>
    simp only [Nat.zero_lt_succ, if_true, Nat.choose_succ_succ n 1, Nat.choose_one_right,
      Nat.reduceSucc, surplus, Nat.succ_sub_one, Nat.cast_succ, Nat.cast_add]
    omega

/-- Count triples of hits with one of their three members marked. -/
theorem three_mul_choose_three (s : ℕ) : 3 * s.choose 3 = s * surplus s := by
  cases s with
  | zero => rfl
  | succ n =>
    rw [Nat.mul_comm 3]
    exact (Nat.add_one_mul_choose_eq n 2).symm

/-- For `s` hits among `k` candidates, `k` times the surplus bounds the marked triples. -/
theorem three_mul_choose_three_le {s k : ℕ} (h : s ≤ k) : 3 * s.choose 3 ≤ k * surplus s := by
  rw [three_mul_choose_three]
  exact Nat.mul_le_mul_right (surplus s) h

/-- The pair-count bound in inequality (6) of the note, with denominators cleared. -/
theorem pair_count_le (K : ℕ) : 2 * K * K.choose 2 ≤ 9 * K.choose 3 + K ^ 2 := by
  cases K with
  | zero => decide
  | succ n =>
    have hn : n ≤ n.choose 2 + 1 := by
      cases n with
      | zero => decide
      | succ m =>
        rw [Nat.choose_succ_succ m 1, Nat.choose_one_right]
        omega
    have htriple : 3 * (n + 1).choose 3 = (n + 1) * n.choose 2 :=
      three_mul_choose_three (n + 1)
    rw [Nat.choose_succ_succ n 1, Nat.choose_one_right]
    nlinarith only [htriple, Nat.mul_le_mul_left (n + 1) hn]

end ErdosSwarm.Erdos530Occupancy

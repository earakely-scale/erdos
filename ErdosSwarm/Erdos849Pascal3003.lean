import ErdosSwarm.Erdos849Small

/-!
# Rows of Pascal's triangle containing 3003

Reflecting the column index into the left half of its row extends `sols_3003` to every interior entry.
-/

namespace ErdosSwarm.Erdos849Small

open Nat

/-- If `choose n k = 3003` with `1 ≤ k < n`, then `n ∈ {14, 15, 78, 3003}`. -/
theorem row_of_choose_eq_3003 {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) (h : choose n k = 3003) :
    n = 14 ∨ n = 15 ∨ n = 78 ∨ n = 3003 := by
  have hrow : n ∈ {r : ℕ | ∃ j ≥ 1, 2 * j ≤ r ∧ choose r j = 3003} := by
    by_cases hleft : 2 * k ≤ n
    · exact ⟨k, hk, hleft, h⟩
    · exact ⟨n - k, by omega, by omega, (choose_symm hkn.le).trans h⟩
  rw [sols_3003] at hrow
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hrow

end ErdosSwarm.Erdos849Small

import ErdosSwarm

/-! Root-import checks for the untrimmed second moment in the Erdős #955 reduction. -/

namespace CheckSemiprimeCollisions

open Filter Finset ErdosSwarm.Erdos955
open _root_.Erdos955 (s)

example {T X : ℕ} (hi : T ^ 2 < X) (ho : 2 * T + 1 ≤ X) :
    (T.primeCounting.choose 2) ^ 2 ≤ 2 * T *
      ∑ a ∈ (range (X + 1)).filter (fun a => 1 < a),
        ((range X).filter (fun n => s n = a)).card ^ 2 :=
  primePairs_sq_le_mul_truncatedAliquotCollisions hi ho

example : Tendsto (fun X : ℕ =>
    (∑ a ∈ (range (X + 1)).filter (fun a => 1 < a),
      (((range X).filter (fun n => s n = a)).card : ℝ) ^ 2) / X) atTop atTop := by
  simpa [truncatedAliquotCollisions] using tendsto_truncatedAliquotCollisions_div

-- Substitute C = 1 in the full hypothesis of the original conditional theorem.
example : ¬ (∀ C : ℕ, 0 < C → ∃ K : ℝ, ∀ᶠ X : ℕ in atTop,
    (∑ a ∈ (range (C * X + 1)).filter (fun a => 1 < a),
      (((range X).filter (fun n => s n = a)).card : ℝ) ^ 2) ≤ K * X) := by
  intro h
  exact not_exists_eventually_truncated_second_moment_le (by simpa using h 1 Nat.zero_lt_one)

private def products (T : ℕ) : Finset ℕ :=
  ((T.primesLE ×ˢ T.primesLE).filter (fun pq => pq.1 < pq.2)).image (fun pq => pq.1 * pq.2)

example : products 0 = ∅ ∧ products 2 = ∅ ∧ products 5 = {6, 10, 15} ∧
    (products 5).image s = {6, 8, 9} := by decide +kernel

-- Two distinct prime pairs with sum 16 give different inputs in the same fibre.
example : s (3 * 13) = 17 ∧ s (5 * 11) = 17 := by decide +kernel

-- At X = 16, input 12 contributes output 16. Input 16 first contributes at X = 17.
example : ((range 16).filter (fun n => s n = 16)) = {12} ∧
    ((range 16).filter (fun n => s n = 15)) = ∅ ∧
    ((range 17).filter (fun n => s n = 15)) = {16} ∧
    truncatedAliquotCollisions 15 = 6 ∧ truncatedAliquotCollisions 16 = 8 ∧
    truncatedAliquotCollisions 17 = 9 := by decide +kernel

-- At X = 26, input 25 joins 6 in the fibre of 6, raising the moment by three.
example : ((range 25).filter (fun n => s n = 6)) = {6} ∧
    ((range 26).filter (fun n => s n = 6)) = {6, 25} ∧
    truncatedAliquotCollisions 25 = 13 ∧ truncatedAliquotCollisions 26 = 16 := by decide +kernel

example : truncatedAliquotCollisions 0 = 0 ∧ truncatedAliquotCollisions 4 = 0 := by decide +kernel

#print axioms primePairs_sq_le_mul_truncatedAliquotCollisions
#print axioms tendsto_truncatedAliquotCollisions_div
#print axioms not_exists_eventually_truncated_second_moment_le

end CheckSemiprimeCollisions

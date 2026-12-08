import ErdosSwarm

/-! # A simultaneous sparse prefix, including empty and overlapping families -/

open Finset ErdosSwarm.Erdos39
open ErdosSwarm.Erdos530Gap (differenceStarts)

example {r : ℕ} (S : Fin r → Finset ℕ) (m : ℕ) :
    ∃ j ≤ m, (m + 1) * (∑ i, (S i ∩ Icc 1 (4 ^ (m + j))).card) ^ 2 ≤
      4 * r * (r * 4 ^ m + 3 * ∑ i, ∑ d ∈ Ico 1 (4 ^ m),
        (differenceStarts (S i) d).card) * 4 ^ j :=
  exists_sparse_pow_four_family_prefix_of_difference_sum S m

example {r : ℕ} (S : Fin r → Finset ℕ) (g m : ℕ)
    (h : ∀ i d, 1 ≤ d → d < 4 ^ m → (differenceStarts (S i) d).card ≤ g) :
    ∃ j ≤ m, (m + 1) * (∑ i, (S i ∩ Icc 1 (4 ^ (m + j))).card) ^ 2 ≤
      4 * r ^ 2 * (3 * g + 1) * 4 ^ (m + j) :=
  exists_sparse_pow_four_family_prefix_of_bounded_differences S g m h

example (S : Fin 0 → Finset ℕ) (m : ℕ) :
    ∃ j ≤ m, (m + 1) * (∑ i, (S i ∩ Icc 1 (4 ^ (m + j))).card) ^ 2 ≤ 0 := by
  simpa only [Nat.mul_zero, Nat.zero_mul] using
    exists_sparse_pow_four_family_prefix_of_difference_sum S m

example {r : ℕ} (S : Fin r → Finset ℕ) :
    (∑ i, (S i ∩ Icc 1 1).card) ^ 2 ≤ 4 * r ^ 2 := by
  obtain ⟨j, hj, h⟩ := exists_sparse_pow_four_family_prefix_of_bounded_differences S 0 0
    (fun _ d hd hlt => by simp only [pow_zero] at hlt; omega)
  obtain rfl := Nat.eq_zero_of_le_zero hj
  simpa using h

-- Both copies contribute their own starts and elements, including the two
-- appearances of the element 1 at the smallest prefix.
private def coincident (_ : Fin 2) : Finset ℕ := {1, 2, 5}

example : (∑ i, (coincident i ∩ Icc 1 4).card) = 4 ∧
    (∑ i, ∑ d ∈ Ico 1 4, (differenceStarts (coincident i) d).card) = 4 := by decide

example : ∃ j ≤ 1, 2 * (∑ i, (coincident i ∩ Icc 1 (4 ^ (1 + j))).card) ^ 2 ≤ 160 * 4 ^ j := by
  have h : (∑ i, ∑ d ∈ Ico 1 (4 ^ 1), (differenceStarts (coincident i) d).card) = 4 := by decide
  have bound := exists_sparse_pow_four_family_prefix_of_difference_sum coincident 1
  rw [h] at bound
  norm_num at bound
  exact bound

private def separated : Fin 2 → Finset ℕ := ![{1}, {5, 6}]

-- At m=1 there are two scales. Multiplying the normalized squares by four
-- shows that the first class has its unique minimum at j=1 and the second at j=0.
example : (separated 0 ∩ Icc 1 16).card ^ 2 < 4 * (separated 0 ∩ Icc 1 4).card ^ 2 ∧
    4 * (separated 1 ∩ Icc 1 4).card ^ 2 < (separated 1 ∩ Icc 1 16).card ^ 2 := by decide

example : ∃ j ≤ 1, 2 * (∑ i, (separated i ∩ Icc 1 (4 ^ (1 + j))).card) ^ 2 ≤
    64 * 4 ^ (1 + j) := by
  apply exists_sparse_pow_four_family_prefix_of_bounded_differences separated 1 1
  intro i d hd hlt
  norm_num at hlt
  fin_cases i <;> interval_cases d <;> decide

#print axioms sum_sq_pow_four_prefixes_le_difference_sum
#print axioms exists_pow_four_scale_of_sum_sq_le
#print axioms sum_sq_pow_four_family_prefixes_le_difference_sum
#print axioms exists_sparse_pow_four_family_prefix_of_difference_sum
#print axioms exists_sparse_pow_four_family_prefix_of_bounded_differences

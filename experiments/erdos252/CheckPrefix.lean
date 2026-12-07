import ErdosSwarm

/-! Check the finite-prefix criterion and the exact prefixes at the two smallest exponents. -/

open scoped Nat ArithmeticFunction.sigma
open ErdosSwarm.Erdos252

-- Check the finite and infinite sums with the factorial indices written out.
example (k p : ℕ) (hk : 2 ≤ k) (hp : max k 2 ≤ p) :
    let term := fun j : ℕ => (σ k (p + j) : ℝ) * ((p - 1)! : ℝ) / ((p + j)! : ℝ)
    let partialSum := ∑ j ∈ Finset.range k, term j
    0 ≤ (∑' j, term j) - partialSum ∧
      (∑' j, term j) - partialSum ≤ 7 / 4 * 2 ^ k / ((p : ℝ) - 1) :=
  sigma_tail_sub_prefix_bounds hk (le_trans (le_max_left _ _) hp)

example (k : ℕ) (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ N : ℕ, ∃ p ≥ N, ∃ m : ℤ,
      let partialSum := ∑ j ∈ Finset.range k,
        (σ k (p + j) : ℝ) * ((p - 1)! : ℝ) / ((p + j)! : ℝ)
      (m : ℝ) + ε ≤ partialSum ∧ partialSum ≤ (m : ℝ) + 1 - ε) :
    Irrational (_root_.Erdos252.erdos_252_sum k) :=
  irrational_of_sigma_prefix_between hk hε h

private theorem prefix_two : sigmaTailPrefix 2 2 = 25 / 6 := by
  norm_num [sigmaTailPrefix, Finset.sum_range_succ, sigmaTailTerm, Nat.factorial,
    show σ 2 2 = 5 by decide, show σ 2 3 = 10 by decide]

example : 25 / 6 ≤ (∑' j, sigmaTailTerm 2 2 j) ∧
    (∑' j, sigmaTailTerm 2 2 j) ≤ 67 / 6 := by
  have h := sigma_tail_sub_prefix_bounds (k := 2) (p := 2) (by decide) (by decide)
  norm_num [prefix_two] at h
  exact h

private theorem prefix_three : sigmaTailPrefix 3 3 = 1051 / 60 := by
  norm_num [sigmaTailPrefix, Finset.sum_range_succ, sigmaTailTerm, Nat.factorial,
    show σ 3 3 = 28 by decide, show σ 3 4 = 73 by decide, show σ 3 5 = 126 by decide]

example : 1051 / 60 ≤ (∑' j, sigmaTailTerm 3 3 j) ∧
    (∑' j, sigmaTailTerm 3 3 j) ≤ 1471 / 60 := by
  have h := sigma_tail_sub_prefix_bounds (k := 3) (p := 3) (by decide) (by decide)
  norm_num [prefix_three] at h
  exact h

#print axioms ErdosSwarm.Erdos252.sigma_le_seven_fourths_mul_pow
#print axioms ErdosSwarm.Erdos252.sigma_tail_sub_prefix_bounds
#print axioms ErdosSwarm.Erdos252.irrational_of_sigma_prefix_between

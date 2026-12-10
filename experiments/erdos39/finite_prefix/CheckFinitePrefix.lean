import ErdosSwarm

/-! # The finite-prefix criterion for Erdős #39

The whole equivalence with the FC side restated token for token, the empty range
below the first threshold, and the exponents at `k = 1` (zero) and `k = 2` (`1/6`). -/

namespace Erdos39

open Filter

/-- The equivalence, with the FC statement of `erdos_39` restated. -/
example : (∃ (A : Set ℕ), A.Infinite ∧ IsSidon A ∧
    ∀ᵉ  (ε  > (0 : ℝ)),
    (· ^ (1 / 2 - ε) : ℕ → ℝ) =O[atTop] fun N => (((Set.Icc 1 N) ∩ A).ncard : ℝ)) ↔
    ∃ T : ℕ → ℕ, StrictMono T ∧ ∀ M : ℕ, ∃ S ⊆ Finset.Icc 1 M, IsSidon (S : Set ℕ) ∧
      ∀ k : ℕ, 1 ≤ k → ∀ n : ℕ, T k ≤ n → n ≤ M →
        (n : ℝ) ^ (1 / 2 - 1 / ((k : ℝ) + 1)) ≤ ((S ∩ Finset.Icc 1 n).card : ℝ) :=
  ErdosSwarm.Erdos39.erdos_39_iff_finitePrefix

end Erdos39

open ErdosSwarm.Erdos39

/-- With thresholds `T k = k + 3`, the cutoff `M = 3` lies below `T 1 = 4`, so the empty set
meets the finite condition. -/
example : ∃ S ⊆ Finset.Icc 1 3, IsSidon (S : Set ℕ) ∧
    ∀ k : ℕ, 1 ≤ k → ∀ n : ℕ, k + 3 ≤ n → n ≤ 3 →
      (n : ℝ) ^ (1 / 2 - 1 / ((k : ℝ) + 1)) ≤ ((S ∩ Finset.Icc 1 n).card : ℝ) :=
  ⟨∅, Finset.empty_subset _, by simp [IsSidon],
    finitePrefix_below_first_threshold (T := (· + 3)) (fun _ _ h => by simpa using h)
      (by norm_num) ∅⟩

/-- At `k = 1` the exponent is zero, so the condition asks for a nonempty prefix. -/
example : (1 : ℝ) / 2 - 1 / (((1 : ℕ) : ℝ) + 1) = 0 := by norm_num

example (S : Finset ℕ) (n : ℕ)
    (h : (n : ℝ) ^ (1 / 2 - 1 / (((1 : ℕ) : ℝ) + 1)) ≤ ((S ∩ Finset.Icc 1 n).card : ℝ)) :
    (S ∩ Finset.Icc 1 n).Nonempty := by
  rw [show (1 : ℝ) / 2 - 1 / (((1 : ℕ) : ℝ) + 1) = 0 by norm_num, Real.rpow_zero] at h
  exact Finset.card_pos.mp (by exact_mod_cast zero_lt_one.trans_le h)

/-- At `k = 2` the exponent is the positive number `1/6`. -/
example : (1 : ℝ) / 2 - 1 / (((2 : ℕ) : ℝ) + 1) = 1 / 6 := by norm_num

example : (0 : ℝ) < 1 / 2 - 1 / (((2 : ℕ) : ℝ) + 1) := by norm_num

/--
info: 'ErdosSwarm.Erdos39.erdos_39_iff_finitePrefix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms erdos_39_iff_finitePrefix

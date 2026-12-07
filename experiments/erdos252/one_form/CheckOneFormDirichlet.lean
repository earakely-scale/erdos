import ErdosSwarm

/-! Check the one-form prime-tuple hypothesis of Erdős #252 at `k = 2`. -/

namespace Erdos252OneFormChecks

open ErdosSwarm.Erdos252

/-- The proved statement is the exact hypothesis of `irrational_of_pred_prime_tuples`
at `k = 2`: positive slopes `ℕ+` and natural offsets, indexed by `Fin (2 - 1)`. -/
example : type_of% @pred_prime_tuples_two =
    (∀ (a : Fin (2 - 1) → ℕ+) (b : Fin (2 - 1) → ℕ),
      (∀ p : ℕ, p.Prime → ∃ n : ℕ, ¬ p ∣ ∏ i, (a i * n + b i)) →
      Set.Infinite {n : ℕ | ∀ i, (a i * n + b i).Prime}) := rfl

/-- It plugs into the reduction with no further argument. -/
example : Irrational (_root_.Erdos252.erdos_252_sum 2) :=
  irrational_of_pred_prime_tuples le_rfl pred_prime_tuples_two

example : type_of% @irrational_erdos_252_sum_two_of_dirichlet =
    Irrational (_root_.Erdos252.erdos_252_sum 2) := rfl

/-- The form `4 n + 3`: `3` misses `7` at `n = 1`, every other prime misses `3`. -/
example : Set.Infinite {n : ℕ | (4 * n + 3).Prime} := by
  have h := pred_prime_tuples_two (fun _ => 4) (fun _ => 3) (by
    intro p hp
    by_cases h3 : p = 3
    · subst h3
      exact ⟨1, by norm_num⟩
    · refine ⟨0, ?_⟩
      simp only [PNat.val_ofNat, mul_zero, zero_add]
      intro hdvd
      exact h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hdvd))
  simpa using h

/-- The first values of `4 n + 3` are `3, 7, 11, 19, 23` at `n = 0, 1, 2, 4, 5`. -/
example : ∀ n ∈ ({0, 1, 2, 4, 5} : Finset ℕ), (4 * n + 3).Prime := by
  decide

/-- The form `n` (slope `1`, offset `0`): every prime misses `1`. This gives
infinitely many primes, matching Mathlib's `Nat.infinite_setOfPred_prime`. -/
example : Set.Infinite {n : ℕ | n.Prime} := by
  have h := pred_prime_tuples_two (fun _ => 1) (fun _ => 0) (by
    intro p hp
    exact ⟨1, by simpa using hp.one_lt.ne'⟩)
  simpa using h

example : Set.Infinite {n : ℕ | n.Prime} := Nat.infinite_setOfPred_prime

/-- The local condition is what forces coprimality: for `2 n + 4` the prime `2`
divides every value, and the helper lemma rejects it. -/
example : ¬ ∀ p : ℕ, p.Prime → ∃ n : ℕ, ¬ p ∣ 2 * n + 4 := by
  intro h
  have := coprime_of_forall_prime_exists_not_dvd h
  norm_num at this

/-- Dirichlet for one form, at an arbitrary bound. -/
example (N : ℕ) : ∃ n > N, (4 * n + 3).Prime :=
  exists_gt_prime_linear_form (by norm_num) (by norm_num) N

end Erdos252OneFormChecks

#print axioms ErdosSwarm.Erdos252.pred_prime_tuples_two
#print axioms ErdosSwarm.Erdos252.irrational_erdos_252_sum_two_of_dirichlet
#print axioms ErdosSwarm.Erdos252.linear_form_prime_infinite
#print axioms ErdosSwarm.Erdos252.exists_gt_prime_linear_form
#print axioms ErdosSwarm.Erdos252.coprime_of_forall_prime_exists_not_dvd

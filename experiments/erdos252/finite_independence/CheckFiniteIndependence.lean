import ErdosSwarm

/-! Checks for finite families of the divisor series in Erdős #252. -/

open ErdosSwarm.Erdos252 Finset

private noncomputable abbrev S := _root_.Erdos252.erdos_252_sum

example (m : ℕ) : PrimeTuples m =
    (∀ (a : Fin m → ℕ+) (b : Fin m → ℕ)
      (_ : ∀ p, p.Prime → ∃ n, ¬ p ∣ ∏ i, (a i * n + b i)),
      Set.Infinite {n | ∀ i : Fin m, (a i * n + b i).Prime}) := rfl

example : type_of% @irrational_range_combination_of_prime_tuples =
    ∀ {k : ℕ}, PrimeTuples (k - 1) → ∀ (c : ℕ → ℤ), (∃ r ≤ k, c r ≠ 0) →
      Irrational (∑ r ∈ range (k + 1), (c r : ℝ) * S r) := rfl

example : type_of% @linearIndependent_one_range_of_prime_tuples =
    ∀ {k : ℕ}, PrimeTuples (k - 1) →
      LinearIndependent ℚ (Fin.cons (1 : ℝ) (fun i : Fin (k + 1) => S i.val)) := rfl

-- The hypothesis is discharged at exponents zero, one and two.
example : LinearIndependent ℚ (Fin.cons (1 : ℝ) (fun i : Fin 1 => S i.val)) :=
  linearIndependent_one_range_of_prime_tuples (k := 0) primeTuples_zero

example : LinearIndependent ℚ (Fin.cons (1 : ℝ) (fun i : Fin 2 => S i.val)) :=
  linearIndependent_one_range_of_prime_tuples (k := 1) primeTuples_zero

example : LinearIndependent ℚ (Fin.cons (1 : ℝ) (fun i : Fin 3 => S i.val)) :=
  linearIndependent_one_range_of_prime_tuples (k := 2) pred_prime_tuples_two

-- Two forms suffice for the first conditional family.
example (hp : PrimeTuples 2) : LinearIndependent ℚ ![(1 : ℝ), S 0, S 1, S 2, S 3] := by
  have h : Fin.cons (1 : ℝ) (fun i : Fin 4 => S i.val) = ![1, S 0, S 1, S 2, S 3] := by
    funext i
    fin_cases i <;> rfl
  rw [← h]
  exact linearIndependent_one_range_of_prime_tuples (k := 3) hp

-- In a sum through exponent six, only the coefficients of S₀ and S₃ survive.
example (hp : PrimeTuples 5) : Irrational (S 0 - 2 * S 3) := by
  let c (r : ℕ) : ℤ := if r = 0 then 1 else if r = 3 then -2 else 0
  have h := irrational_range_combination_of_prime_tuples (k := 6) hp c ⟨3, by decide, by decide⟩
  simpa [c, sum_range_succ, sub_eq_add_neg] using h

#print axioms ErdosSwarm.Erdos252.primeTuples_zero
#print axioms ErdosSwarm.Erdos252.PrimeTuples.mono
#print axioms ErdosSwarm.Erdos252.irrational_range_combination_of_prime_tuples
#print axioms ErdosSwarm.Erdos252.linearIndependent_one_range_of_prime_tuples

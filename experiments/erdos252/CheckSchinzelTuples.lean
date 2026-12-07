import ErdosSwarm

/-! Exact FC hypotheses, the cubic consequence and boundary cases for the linear forms. -/

open ErdosSwarm.Erdos252

private abbrev SchinzelHypothesis : Prop :=
  ∀ fs : Finset (Polynomial ℤ), (∀ f ∈ fs, BunyakovskyCondition f) → SchinzelCondition fs →
    Infinite ↥{n : ℤ | ∀ f ∈ fs, Prime (f.eval n).natAbs}

-- The pinned Schinzel statement counts integer inputs, including negative inputs.
example : (type_of% @_root_.Erdos252.erdos_252.variants.schinzel) =
    (SchinzelHypothesis → ∀ k, Irrational (_root_.Erdos252.erdos_252_sum k)) := rfl

private abbrev PrimeTuples (k : ℕ) : Prop :=
  ∀ (a : Fin k → ℕ+) (b : Fin k → ℕ),
    (∀ p : ℕ, p.Prime → ∃ n : ℕ, ¬ p ∣ ∏ i, (a i * n + b i)) →
      Set.Infinite {n : ℕ | ∀ i : Fin k, (a i * n + b i).Prime}

example : (type_of% @_root_.Erdos252.erdos_252.variants.prime_tuples) =
    (∀ {k : ℕ}, 4 ≤ k → PrimeTuples k → Irrational (_root_.Erdos252.erdos_252_sum k)) := rfl

section

variable (hs : ∀ (fs : Finset (Polynomial ℤ)),
  (∀ f ∈ fs, BunyakovskyCondition f) → SchinzelCondition fs →
  Infinite ↑{n | ∀ f ∈ fs, Prime (Polynomial.eval (↑n) f).natAbs})
include hs

example {k : ℕ} (a : Fin k → ℕ+) (b : Fin k → ℕ)
    (hab : ∀ p, p.Prime → ∃ n, ¬ p ∣ ∏ i, (a i * n + b i)) :
    Set.Infinite {n | ∀ i : Fin k, (a i * n + b i).Prime} :=
  prime_tuples_of_schinzel hs a b hab

example : type_of% @_root_.Erdos252.erdos_252.variants.k_eq_three := k_eq_three_of_schinzel hs

-- With zero forms every natural input is a solution.
example : (Set.univ : Set ℕ).Infinite := by
  simpa using prime_tuples_of_schinzel hs (k := 0) (fun _ => 1) (fun _ => 0)
    (fun p hp => ⟨0, by simpa using hp.not_dvd_one⟩)

-- Repeated copies of X permit a zero constant coefficient.
example : Set.Infinite {n : ℕ | n.Prime} := by
  simpa using prime_tuples_of_schinzel hs (k := 2) (fun _ => 1) (fun _ => 0)
    (fun p hp => ⟨1, by simpa using hp.not_dvd_one⟩)

-- For 6n+5 and 6n+7, the products at zero and one are coprime.
example : Set.Infinite {n : ℕ | (6 * n + 5).Prime ∧ (6 * n + 7).Prime} := by
  let a : Fin 2 → ℕ+ := fun _ => 6
  let b : Fin 2 → ℕ := ![5, 7]
  have h := prime_tuples_of_schinzel hs a b (fun p hp => by
    by_cases h₀ : p ∣ 35
    · refine ⟨1, ?_⟩
      rw [Fin.prod_univ_two]
      change ¬ p ∣ 143
      intro h₁
      exact hp.not_dvd_one (show p ∣ Nat.gcd 35 143 from Nat.dvd_gcd h₀ h₁)
    · exact ⟨0, by rw [Fin.prod_univ_two]; exact h₀⟩)
  simpa [a, b, Fin.forall_fin_two] using h

end

-- At the negative input −1, the reflected forms recover the tuple at natural input 286.
example :
    let x : ℤ := -1
    let d : ℤ := 2 * (11 * 13) - 1
    let n := d.natAbs * x.natAbs + 1
    (6 * x + 11).natAbs.Prime ∧ (6 * x + 13).natAbs.Prime ∧
      (d * 6 * x - 11).natAbs = 6 * n + 5 ∧ (d * 6 * x - 13).natAbs = 6 * n + 7 ∧
      n = 286 ∧ (6 * n + 5).Prime ∧ (6 * n + 7).Prime := by decide +kernel

#print axioms prime_tuples_of_schinzel
#print axioms k_eq_three_of_schinzel

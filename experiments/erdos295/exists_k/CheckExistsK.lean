import ErdosSwarm

/-!
# Check: Erdős #295, `Erdos295.exists_k` and a lower bound for `Erdos295.k`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos295/exists_k/CheckExistsK.lean`
-/

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos295.exists_k := @ErdosSwarm.Results.erdos_295_exists_k

-- The same statement, written out token for token as in FC 295.lean:36.
section Literal

open scoped Real

example (N : ℕ) : ∃ (k : ℕ) (n : Fin k → ℕ),
    (∀ i, N ≤ n i) ∧ StrictMono n ∧ ∑ i, (1 / n i : ℝ) = 1 :=
  ErdosSwarm.Erdos295.exists_k N

end Literal

-- Instances: `N = 0` and `N = 1000`, and the greedy step on `2 / 7` with denominators `> 3`.
example : ∃ (k : ℕ) (n : Fin k → ℕ), (∀ i, 0 ≤ n i) ∧ StrictMono n ∧ ∑ i, (1 / n i : ℝ) = 1 :=
  ErdosSwarm.Erdos295.exists_k 0
example : ∃ (k : ℕ) (n : Fin k → ℕ), (∀ i, 1000 ≤ n i) ∧ StrictMono n ∧
    ∑ i, (1 / n i : ℝ) = 1 :=
  ErdosSwarm.Erdos295.exists_k 1000
example : ∃ S : Finset ℕ, (∀ s ∈ S, 3 < s) ∧ ∑ s ∈ S, (1 / s : ℚ) = 2 / 7 :=
  ErdosSwarm.Erdos295.exists_finset_sum_eq_div 2 7 3 (by norm_num) (by norm_num)

-- An explicit witness for `N = 2`: `1/2 + 1/3 + 1/6 = 1`, so `k 2 ≤ 3`.
example : Erdos295.k 2 ≤ 3 := by
  apply Nat.sInf_le
  refine ⟨![2, 3, 6], ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp
  · intro i j h; fin_cases i <;> fin_cases j <;> simp_all [Fin.lt_def]
  · simp [Fin.sum_univ_three]; norm_num

-- `k N` is attained, and the lower bound `(e - 1)(N - 1) ≤ k N`.
example (N : ℕ) : ∃ n : Fin (Erdos295.k N) → ℕ,
    (∀ i, N ≤ n i) ∧ StrictMono n ∧ ∑ i, (1 / n i : ℝ) = 1 := ErdosSwarm.Erdos295.k_spec N
example (N : ℕ) : (Real.exp 1 - 1) * ((N : ℝ) - 1) ≤ Erdos295.k N := ErdosSwarm.Erdos295.k_lower N

-- So `k 2 ≥ 2` (since `e - 1 > 1`): a single unit fraction `1/n` with `n ≥ 2` is not `1`.
example : 2 ≤ Erdos295.k 2 := by
  have h := ErdosSwarm.Erdos295.k_lower 2
  have he := Real.add_one_lt_exp (x := 1) one_ne_zero
  have : (1 : ℝ) < Erdos295.k 2 := by push_cast at h; linarith
  exact_mod_cast this

#print axioms ErdosSwarm.Results.erdos_295_exists_k
#print axioms ErdosSwarm.Erdos295.exists_k
#print axioms ErdosSwarm.Erdos295.k_spec
#print axioms ErdosSwarm.Erdos295.k_lower

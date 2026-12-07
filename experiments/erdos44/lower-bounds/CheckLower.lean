import ErdosSwarm

/-!
# Check: Erdős #44, `sidon_set_lower_bound` and `greedy_sidon_construction`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos44/lower-bounds/CheckLower.lean`
-/

-- The FC statements, taken verbatim by `type_of%` with `_root_`-qualified names.
example : type_of% @_root_.Erdos44.sidon_set_lower_bound :=
  ErdosSwarm.Results.erdos_44_sidon_set_lower_bound

example : type_of% @_root_.Erdos44.greedy_sidon_construction :=
  ErdosSwarm.Results.erdos_44_greedy_sidon_construction

-- The same statements, written out token for token as in FC (lines 129 and 138 of 44.lean),
-- under FC's `open Function Set Finset`.
open Function Set Finset in
example (N : ℕ) (hN : 1 ≤ N) :
    ∃ᵉ (A ⊆ Finset.Icc 1 N), IsSidon (A : Set ℕ) ∧ Real.sqrt N / 2 ≤ A.card :=
  ErdosSwarm.Erdos44.sidon_set_lower_bound N hN

open Function Set Finset in
example (N : ℕ) (hN : 1 ≤ N) :
    ∃ᵉ (A ⊆ Finset.Icc 1 N), IsSidon (A : Set ℕ) ∧ N ≤ A.card ^ 3 :=
  ErdosSwarm.Erdos44.greedy_sidon_construction N hN

-- Both statements applied at `N = 1`, `N = 100` and `N = 1000`.
example : ∃ᵉ (A ⊆ Finset.Icc 1 1), IsSidon (A : Set ℕ) ∧ Real.sqrt (1 : ℕ) / 2 ≤ A.card :=
  ErdosSwarm.Erdos44.sidon_set_lower_bound 1 le_rfl

example : ∃ᵉ (A ⊆ Finset.Icc 1 1), IsSidon (A : Set ℕ) ∧ 1 ≤ A.card ^ 3 :=
  ErdosSwarm.Erdos44.greedy_sidon_construction 1 le_rfl

example : ∃ᵉ (A ⊆ Finset.Icc 1 100), IsSidon (A : Set ℕ) ∧ Real.sqrt (100 : ℕ) / 2 ≤ A.card :=
  ErdosSwarm.Erdos44.sidon_set_lower_bound 100 (by norm_num)

example : ∃ᵉ (A ⊆ Finset.Icc 1 100), IsSidon (A : Set ℕ) ∧ 100 ≤ A.card ^ 3 :=
  ErdosSwarm.Erdos44.greedy_sidon_construction 100 (by norm_num)

example : ∃ᵉ (A ⊆ Finset.Icc 1 1000), IsSidon (A : Set ℕ) ∧ Real.sqrt (1000 : ℕ) / 2 ≤ A.card :=
  ErdosSwarm.Erdos44.sidon_set_lower_bound 1000 (by norm_num)

example : ∃ᵉ (A ⊆ Finset.Icc 1 1000), IsSidon (A : Set ℕ) ∧ 1000 ≤ A.card ^ 3 :=
  ErdosSwarm.Erdos44.greedy_sidon_construction 1000 (by norm_num)

-- Concrete sizes: `{1}` has a nonempty Sidon subset; `{1, …, 100}` has a Sidon subset of size
-- at least `5 = √100 / 2`; `{1, …, 1000}` one of size at least `16 > √1000 / 2` and, from the
-- cube bound alone, at least `10` (as `1000 ≤ 10 ^ 3`).
example : ∃ A ⊆ Finset.Icc 1 1, IsSidon (A : Set ℕ) ∧ 1 ≤ A.card := by
  obtain ⟨A, hA, hS, hc⟩ := ErdosSwarm.Erdos44.greedy_sidon_construction 1 le_rfl
  refine ⟨A, hA, hS, ?_⟩
  rcases Nat.eq_zero_or_pos A.card with h | h
  · rw [h] at hc
    norm_num at hc
  · exact h

example : ∃ A ⊆ Finset.Icc 1 1000, IsSidon (A : Set ℕ) ∧ 16 ≤ A.card := by
  obtain ⟨A, hA, hS, hc⟩ := ErdosSwarm.Erdos44.sidon_set_lower_bound 1000 (by norm_num)
  refine ⟨A, hA, hS, ?_⟩
  by_contra! h
  have h15 : (A.card : ℝ) ≤ 15 := by exact_mod_cast Nat.le_of_lt_succ h
  have hs : Real.sqrt ((1000 : ℕ) : ℝ) ≤ 15 * 2 := (div_le_iff₀ (by norm_num)).mp (hc.trans h15)
  have h3 := (Real.sqrt_le_left (by norm_num)).mp hs
  norm_num at h3

example : ∃ A ⊆ Finset.Icc 1 100, IsSidon (A : Set ℕ) ∧ 5 ≤ A.card := by
  obtain ⟨A, hA, hS, hc⟩ := ErdosSwarm.Erdos44.sidon_set_lower_bound 100 (by norm_num)
  refine ⟨A, hA, hS, ?_⟩
  have h10 : Real.sqrt (100 : ℕ) = 10 := by
    rw [show ((100 : ℕ) : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h10] at hc
  exact_mod_cast (by linarith : (5 : ℝ) ≤ A.card)

example : ∃ A ⊆ Finset.Icc 1 1000, IsSidon (A : Set ℕ) ∧ 10 ≤ A.card := by
  obtain ⟨A, hA, hS, hc⟩ := ErdosSwarm.Erdos44.greedy_sidon_construction 1000 (by norm_num)
  refine ⟨A, hA, hS, ?_⟩
  by_contra! h
  have : A.card ^ 3 ≤ 9 ^ 3 := Nat.pow_le_pow_left (by omega) 3
  omega

#print axioms ErdosSwarm.Results.erdos_44_sidon_set_lower_bound
#print axioms ErdosSwarm.Results.erdos_44_greedy_sidon_construction
#print axioms ErdosSwarm.Erdos44.le_four_mul_h_sq
#print axioms ErdosSwarm.Erdos44.le_h_cube

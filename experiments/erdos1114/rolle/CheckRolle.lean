import ErdosSwarm

/-!
# Check: Erdős #1114, `Erdos1114.erdos_1114.variants.rolle`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos1114/rolle/CheckRolle.lean`
-/

open Polynomial

-- The FC statement, taken verbatim by `type_of%` with a `_root_`-qualified name.
example : type_of% @_root_.Erdos1114.erdos_1114.variants.rolle :=
  @ErdosSwarm.Results.erdos_1114_variants_rolle

-- The same statement, written out token for token as in FC.
example {N : ℕ} {a d : ℝ} (hd : 0 < d) {f : ℝ[X]}
    (hdegree : f.natDegree = N + 1)
    (hroots : ∀ j : ℕ, j ≤ N → f.eval (a + d * j) = 0) :
    (∀ k : ℕ, k < N →
      ∃! x : ℝ, x ∈ Set.Ioo (a + d * k) (a + d * (k + 1)) ∧ f.derivative.eval x = 0) ∧
    (∀ x : ℝ, f.derivative.eval x = 0 →
      ∃ k : ℕ, k < N ∧ x ∈ Set.Ioo (a + d * k) (a + d * (k + 1))) :=
  ErdosSwarm.Erdos1114.rolle hd hdegree hroots

-- Instance `N = 2`, `a = 0`, `d = 1`: `f = X (X - 1) (X - 2)`. Then `f' = 3X² - 6X + 2` has
-- exactly one zero in `(0, 1)`, exactly one in `(1, 2)`, and every zero lies in one of them.
example :
    (∃! x : ℝ, x ∈ Set.Ioo 0 1 ∧ (X * (X - 1) * (X - 2) : ℝ[X]).derivative.eval x = 0) ∧
    (∃! x : ℝ, x ∈ Set.Ioo 1 2 ∧ (X * (X - 1) * (X - 2) : ℝ[X]).derivative.eval x = 0) ∧
    (∀ x : ℝ, (X * (X - 1) * (X - 2) : ℝ[X]).derivative.eval x = 0 → x ∈ Set.Ioo 0 2) := by
  have hdeg : (X * (X - 1) * (X - 2) : ℝ[X]).natDegree = 2 + 1 := by
    compute_degree!
  have hroots : ∀ j : ℕ, j ≤ 2 →
      (X * (X - 1) * (X - 2) : ℝ[X]).eval (0 + 1 * (j : ℝ)) = 0 := by
    intro j hj
    interval_cases j <;> simp
  obtain ⟨h1, h2⟩ := ErdosSwarm.Erdos1114.rolle (a := 0) one_pos hdeg hroots
  refine ⟨?_, ?_, ?_⟩
  · simpa using h1 0 (by norm_num)
  · simpa [one_add_one_eq_two] using h1 1 (by norm_num)
  · intro x hx
    obtain ⟨k, hk, hxk⟩ := h2 x hx
    simp only [zero_add, one_mul, Set.mem_Ioo] at hxk
    have hk' : (k : ℝ) + 1 ≤ 2 := by exact_mod_cast hk
    exact ⟨lt_of_le_of_lt (Nat.cast_nonneg k) hxk.1, by linarith [hxk.2]⟩

-- Edge case `N = 0`: a polynomial of degree one has a derivative with no zero at all.
example : ∀ x : ℝ, (X - C 5 : ℝ[X]).derivative.eval x ≠ 0 := by
  have hdeg : (X - C 5 : ℝ[X]).natDegree = 0 + 1 := by
    compute_degree!
  have hroots : ∀ j : ℕ, j ≤ 0 → (X - C 5 : ℝ[X]).eval (5 + 1 * (j : ℝ)) = 0 := by
    intro j hj
    obtain rfl : j = 0 := by omega
    simp
  intro x hx
  obtain ⟨k, hk, -⟩ := (ErdosSwarm.Erdos1114.rolle one_pos hdeg hroots).2 x hx
  exact Nat.not_lt_zero k hk

#print axioms ErdosSwarm.Results.erdos_1114_variants_rolle
#print axioms ErdosSwarm.Erdos1114.rolle
#print axioms ErdosSwarm.Erdos1114.exists_derivative_root
#print axioms ErdosSwarm.Erdos1114.derivative_ne_zero_of_natDegree

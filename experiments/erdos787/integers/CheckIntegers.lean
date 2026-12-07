import ErdosSwarm

/-!
# Check: Erdős #787, `erdos_787.variants.integers`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos787/integers/CheckIntegers.lean`
-/

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos787.erdos_787.variants.integers :=
  ErdosSwarm.Results.erdos_787_variants_integers

-- The same statement, written out token for token as in FC 787.lean.
section Literal

open Erdos787

example : ∀ n : ℕ, g ℤ n = g ℝ n := ErdosSwarm.Results.erdos_787_variants_integers

-- `g` unfolds to FC's supremum.
example (n : ℕ) : g ℤ n = sSup {m : ℕ | ∀ A : Finset ℤ, A.card = n →
    ∃ B ⊆ A, m ≤ B.card ∧ Disjoint B.restrictedSumset A} := rfl

example (n : ℕ) : g ℝ n = sSup {m : ℕ | ∀ A : Finset ℝ, A.card = n →
    ∃ B ⊆ A, m ≤ B.card ∧ Disjoint B.restrictedSumset A} := rfl

end Literal

open ErdosSwarm.Erdos787

-- Both directions of the transfer, for every `n` and `m`.
example (n m : ℕ)
    (h : ∀ A : Finset ℤ, A.card = n → ∃ B ⊆ A, m ≤ B.card ∧ Disjoint B.restrictedSumset A) :
    ∀ A : Finset ℝ, A.card = n → ∃ B ⊆ A, m ≤ B.card ∧ Disjoint B.restrictedSumset A :=
  transfer exists_int_map h

example (n m : ℕ)
    (h : ∀ A : Finset ℝ, A.card = n → ∃ B ⊆ A, m ≤ B.card ∧ Disjoint B.restrictedSumset A) :
    ∀ A : Finset ℤ, A.card = n → ∃ B ⊆ A, m ≤ B.card ∧ Disjoint B.restrictedSumset A :=
  transfer (fun _ => ⟨Int.cast, Int.cast_injective.injOn, fun a _ b _ _ => Int.cast_add a b⟩) h

-- An integer model of `{1, √2, 1 + √2}`: injective, and it keeps the relation `1 + √2 = 1 + √2`.
example : ∃ φ : ℝ → ℤ, Set.InjOn φ ({1, √2, 1 + √2} : Finset ℝ) ∧
    φ (1 + √2) = φ 1 + φ √2 := by
  classical
  obtain ⟨φ, hinj, hadd⟩ := exists_int_map ({1, √2, 1 + √2} : Finset ℝ)
  exact ⟨φ, hinj, hadd 1 (by simp) √2 (by simp) (by simp)⟩

-- A `ℚ`-linear functional on `ℝ` that vanishes at neither `1` nor `√2 - 1`.
example : ∃ f : ℝ →ₗ[ℚ] ℚ, f 1 ≠ 0 ∧ f (√2 - 1) ≠ 0 := by
  classical
  have h2 : √2 - 1 ≠ 0 := by
    have : (1 : ℝ) < √2 := by
      rw [show (1 : ℝ) = √1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  obtain ⟨f, hf⟩ := exists_linear_ne_zero ({1, √2 - 1} : Finset ℝ) (by
    intro v hv
    rcases Finset.mem_insert.1 hv with rfl | hv
    · exact one_ne_zero
    · rw [Finset.mem_singleton.1 hv]; exact h2)
  exact ⟨f, hf 1 (by simp), hf _ (by simp)⟩

-- The pull-back step alone: a good subset of `φ(A)` gives one of `A`.
example (A : Finset ℤ) (m : ℕ)
    (h : ∃ B' ⊆ A.image (Int.cast : ℤ → ℝ), m ≤ B'.card ∧
      Disjoint B'.restrictedSumset (A.image (Int.cast : ℤ → ℝ))) :
    ∃ B ⊆ A, m ≤ B.card ∧ Disjoint B.restrictedSumset A :=
  exists_of_image Int.cast_injective.injOn (fun a _ b _ _ => Int.cast_add a b) h

#print axioms ErdosSwarm.Results.erdos_787_variants_integers
#print axioms ErdosSwarm.Erdos787.g_int_eq_g_real

import ErdosSwarm

/-!
Fixture for Erdős #392, `variants.implication` (Cambie): the `a_t ≤ n` asymptotic
(`variants.lower`) implies the `a_t ≤ n ^ 2` asymptotic (`erdos_392`).
Run from the repository root with `lake env lean -DwarningAsError=true` on this file.
-/

open ErdosSwarm.Erdos392
open scoped Nat

/-- The Results export has the verbatim FC type. -/
example : type_of% @_root_.Erdos392.erdos_392.variants.implication :=
  ErdosSwarm.Results.erdos_392_variants_implication

example : type_of% @_root_.Erdos392.erdos_392.variants.implication :=
  ErdosSwarm.Erdos392.implication

-- `lengths n B` is the FC set: lengths of monotone factorisations of `n!` with factors `≤ B`
example (n : ℕ) : lengths n (n ^ 2) = { t + 1 | (t) (_ : ∃ a : Fin (t + 1) → ℕ,
    (n)! = ∏ i, a i ∧ Monotone a ∧ a (Fin.last t) ≤ n ^ 2) } := rfl

-- `4! = 2 · 3 · 4` (three factors `≤ 4`); pairing `1 · 2` and `3 · 4` gives `4! = 2 · 12`
example : 3 ∈ lengths 4 4 := ⟨2, ⟨![2, 3, 4], by decide, by decide, by decide⟩, rfl⟩
example : 2 ∈ lengths 4 (4 ^ 2) := ⟨1, ⟨![2, 12], by decide, by decide, by decide⟩, rfl⟩
example : 4 ∈ lengths 4 4 := self_mem_lengths (by norm_num)

-- the pairing bound `2 A(n) ≤ A_low(n) + 1` and the counting bound `n! ≤ (n ^ 2) ^ A(n)`
example {n m₁ m₂ : ℕ} (h₁ : IsLeast (lengths n n) m₁) (h₂ : IsLeast (lengths n (n ^ 2)) m₂) :
    2 * m₂ ≤ m₁ + 1 := two_mul_le h₁ h₂
example {n m : ℕ} (h : m ∈ lengths n (n ^ 2)) : (n)! ≤ (n ^ 2) ^ m := factorial_le_pow h

-- the Stirling lower bound `A(n) ≥ n / 2 − n / (2 log n)`
example (n : ℕ) : (n : ℝ) * Real.log n - n ≤ Real.log (n)! := log_factorial_ge n
example {n m : ℕ} (hn : 2 ≤ n) (h : m ∈ lengths n (n ^ 2)) :
    0 ≤ (m : ℝ) - n / 2 + n / (2 * Real.log n) := lower_bound hn h

/--
info: 'ErdosSwarm.Erdos392.implication' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos392.implication

/--
info: 'ErdosSwarm.Results.erdos_392_variants_implication' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_392_variants_implication

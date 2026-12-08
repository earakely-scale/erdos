import ErdosSwarm

/-! # Base-four decomposition and prefix counts for Erdős problem 28 -/

open ErdosSwarm.Erdos28
open scoped Pointwise

example (n : ℕ) :
    ∃! p : ℕ × ℕ, p.1 ∈ radixCantor ∧ p.2 ∈ radixCantor ∧ p.1 + 2 * p.2 = n :=
  existsUnique_radixCantor_mixed n

example (k : ℕ) : prefixCount radixCantor (4 ^ k) = 2 ^ k :=
  prefixCount_radixCantor_pow_four k

example (k : ℕ) : prefixCount (radixCantor + radixCantor) (4 ^ k) = 3 ^ k :=
  prefixCount_radixCantor_add_self_pow_four k

example : prefixCount radixCantor 1 = 1 ∧ prefixCount (radixCantor + radixCantor) 1 = 1 :=
  ⟨prefixCount_radixCantor_pow_four 0, prefixCount_radixCantor_add_self_pow_four 0⟩

example : prefixCount radixCantor 64 = 8 ∧ prefixCount (radixCantor + radixCantor) 64 = 27 :=
  ⟨prefixCount_radixCantor_pow_four 3, prefixCount_radixCantor_add_self_pow_four 3⟩

example : 2 ∈ radixCantor + radixCantor ∧ 3 ∉ radixCantor + radixCantor := by
  rw [radixCantor_add_self]
  simp [baseFourDigitsLT]

-- The base-four digits of 11 are 2 and 3. Their low bits encode 1 and
-- their high bits encode 5, so the mixed expression is 1 + 2 * 5.
example (p : ℕ × ℕ) (hp : p.1 ∈ radixCantor ∧ p.2 ∈ radixCantor ∧ p.1 + 2 * p.2 = 11) :
    p = (1, 5) := by
  apply (existsUnique_radixCantor_mixed 11).unique hp
  simp [radixCantor, baseFourDigitsLT]

#print axioms existsUnique_radixCantor_mixed
#print axioms prefixCount_radixCantor_pow_four
#print axioms prefixCount_radixCantor_add_self_pow_four

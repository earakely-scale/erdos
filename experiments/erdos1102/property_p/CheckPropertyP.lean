import ErdosSwarm

/-!
# Fixture for Erdős #1102 `exists_sequence_with_P`

Root-only check (`import ErdosSwarm`): the Results export has exactly FC's type, the literal
FC statement follows, and the construction's three ingredients are restated: the shift
`i + 1` is killed by `(q i)²`, the sequence is strictly increasing, and `A j ≤ f j · j`.
-/

open Filter Set

/-- The Results entry. -/
example : type_of% @_root_.Erdos1102.erdos_1102.exists_sequence_with_P :=
  ErdosSwarm.Results.erdos_1102_exists_sequence_with_P

/-- The literal FC statement. -/
example (f : ℕ → ℕ) (h_inf : Tendsto f atTop atTop)
    (h_pos : ∀ n, f n ≠ 0) :
    ∃ A : ℕ → ℕ, StrictMono A ∧
    Erdos1102.HasPropertyP (range A) ∧
    ∀ j : ℕ, (A j : ℝ) / j ≤ f j :=
  ErdosSwarm.Erdos1102.exists_sequence_with_P f h_inf h_pos

namespace ErdosSwarm.Erdos1102

/-- Once the phase reaches `n`, the square of the `(n - 1)`-st prime divides `n + A j`. -/
example (f : ℕ → ℕ) {n j : ℕ} (hn : 1 ≤ n) (hj : n ≤ κ f j) : sq (n - 1) ∣ n + A f j :=
  sq_dvd_add_A f hn hj

example (f : ℕ → ℕ) : StrictMono (A f) := A_strictMono f

example (f : ℕ → ℕ) (h_pos : ∀ n, f n ≠ 0) (j : ℕ) : A f j ≤ f j * j := A_le f h_pos j

/-- The moduli: `sq 0 = 4`, `sq 1 = 9`, and `M 2 = 36`. -/
example : sq 0 = 4 ∧ sq 1 = 9 ∧ M 2 = 36 := by
  simp [sq, M, Finset.prod_range_succ, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]

end ErdosSwarm.Erdos1102

#print axioms ErdosSwarm.Erdos1102.exists_sequence_with_P
#print axioms ErdosSwarm.Results.erdos_1102_exists_sequence_with_P

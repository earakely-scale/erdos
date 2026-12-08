import ErdosSwarm

/-!
# Check: Erdős #1100, `variants.eq_omega`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos1100/eq_omega/CheckEqOmega.lean`
-/

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos1100.erdos_1100.variants.eq_omega :=
  @ErdosSwarm.Results.erdos_1100_variants_eq_omega

-- The same statement, written out token for token as in FC 1100.lean.
section Literal

open Filter Asymptotics
open scoped ArithmeticFunction.omega

namespace Erdos1100

example (k : ℕ) :
    ∃ n : ℕ, Squarefree n ∧ ω n = k ∧ tauPerp n = k :=
  ErdosSwarm.Results.erdos_1100_variants_eq_omega k

end Erdos1100

end Literal

section Instance

open scoped ArithmeticFunction.omega
open Erdos1100 ErdosSwarm.Erdos1100

-- `42 = 2 · 3 · 7` is spread: `3 > 2` and `7 > 2 · 3`.
theorem spread_42 : Spread 42 := by
  intro p hp hpn e he hlt
  have hp' : p ∈ Nat.divisors 42 := Nat.mem_divisors.mpr ⟨hpn, by norm_num⟩
  have he' : e ∈ Nat.divisors 42 := Nat.mem_divisors.mpr ⟨he, by norm_num⟩
  rw [show Nat.divisors 42 = {1, 2, 3, 6, 7, 14, 21, 42} by decide] at hp' he'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp' he'
  rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases he' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    have h2 := hlt 2 Nat.prime_two <;> have h3 := hlt 3 Nat.prime_three <;>
    have h7 := hlt 7 (by norm_num) <;> revert hp h2 h3 h7 <;> norm_num

theorem omega_42 : ω 42 = 3 := by
  rw [show (42 : ℕ) = 2 * 3 * 7 by norm_num,
    ArithmeticFunction.cardDistinctFactors_mul (by norm_num),
    ArithmeticFunction.cardDistinctFactors_mul (by norm_num),
    ArithmeticFunction.cardDistinctFactors_apply_prime (by norm_num),
    ArithmeticFunction.cardDistinctFactors_apply_prime (by norm_num),
    ArithmeticFunction.cardDistinctFactors_apply_prime (by norm_num)]

-- Divisors `1, 2, 3, 6, 7, 14, 21, 42`: the coprime consecutive pairs are `(1,2), (2,3), (6,7)`.
example : tauPerp 42 = 3 :=
  le_antisymm (omega_42 ▸ tauPerp_le_omega (by norm_num) spread_42)
    (omega_42 ▸ erdos_1100.variants.omega_le 42 (by norm_num))

end Instance

#print axioms ErdosSwarm.Results.erdos_1100_variants_eq_omega

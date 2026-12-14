import ErdosSwarm.Erdos364Small

/-!
# Fixture for `ErdosSwarm.Erdos364Small`

FC `ErdosProblems/364.lean`, line 34 (`erdos_364`), restated token for token and checked against
its `type_of%` by `rfl`, then proved with `n ≤ 1000000 ∧` added inside the existential; the
axioms are pinned.
-/

namespace Erdos364

open Nat ErdosSwarm.Erdos364Check ErdosSwarm.Erdos364Small

example : (type_of% Erdos364.erdos_364) =
    ¬ ∃ (n : ℕ), Powerful n ∧ Powerful (n + 1) ∧ Powerful (n + 2) := rfl

example : ¬ ∃ (n : ℕ), n ≤ 1000000 ∧ Powerful n ∧ Powerful (n + 1) ∧ Powerful (n + 2) :=
  erdos_364_le_1000000

-- An instance: `675 = 3³·5²` and `676 = 2²·13²` are consecutive powerful numbers,
-- so the triple at 675 fails only at `677`, a prime.
example : Powerful 675 ∧ Powerful 676 := by
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · rw [show (675 : ℕ) = 3 ^ 3 * 5 ^ 2 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_prime_pow (by norm_num) Nat.prime_three,
      Nat.primeFactors_prime_pow (by norm_num) (by norm_num : Nat.Prime 5)] at hp
    simp only [Finset.mem_union, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> norm_num
  · rw [show (676 : ℕ) = 2 ^ 2 * 13 ^ 2 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two,
      Nat.primeFactors_prime_pow (by norm_num) (by norm_num : Nat.Prime 13)] at hp
    simp only [Finset.mem_union, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> norm_num
example : ¬ (Powerful 675 ∧ Powerful 676 ∧ Powerful 677) := fun h =>
  erdos_364_le_1000000 ⟨675, by norm_num, h⟩
example : 675 % 36 = 27 := by norm_num

-- The checker on its own: at `n = 21123 = 3²·2347` no prime `5 ≤ p ≤ 997` divides
-- `21123`, `21124 = 2²·5281` or `21125 = 5³·13²` exactly once, and the cofactor phase finds
-- `21124 / 4 = 5281` at `s = 4`. The first block also passes at `q = 18` (`n = 655, 675, 683`).
example : ph1 21123 ps = false ∧ ph2 21123 1 3 = false ∧ ph2 21123 1 4 = true := by
  decide +kernel
example : good36 18 = true := by decide +kernel

/--
info: 'ErdosSwarm.Erdos364Small.erdos_364_le_1000000' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos364Small.erdos_364_le_1000000

end Erdos364

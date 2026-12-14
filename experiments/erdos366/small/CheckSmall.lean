import ErdosSwarm.Erdos366Small

/-!
# Fixture for `ErdosSwarm.Erdos366Small`

FC `ErdosProblems/366.lean`, lines 34 (`erdos_366`) and 60–61 (`erdos_366.variants.weaker`),
restated token for token and checked against their `type_of%` by `rfl`, then proved with
`n ≤ 1000000 ∧` added inside the existential; the axioms are pinned.
-/

namespace Erdos366

open Nat ErdosSwarm.Erdos366Check ErdosSwarm.Erdos366Small

example : (type_of% Erdos366.erdos_366) = ∃ n > 0, (2).Full n ∧ (3).Full (n + 1) := rfl

example : (type_of% Erdos366.erdos_366.variants.weaker) =
    ∃ n > 0, (3).Full n ∧ (3).Full (n + 1) := rfl

example : ¬ ∃ n > 0, n ≤ 1000000 ∧ (2).Full n ∧ (3).Full (n + 1) := erdos_366_le_1000000

example : ¬ ∃ n > 0, n ≤ 1000000 ∧ (3).Full n ∧ (3).Full (n + 1) :=
  erdos_366_weaker_le_1000000

-- An instance: `35937 = 3³·11³` is 3-full, and `35936 = 2⁵·1123` fails to be 2-full only at the
-- prime `1123 > 997`. Here `P ^ 20` is a multiple of `35937` and no `p` in `ps` works, so the
-- cofactor phase is needed: it finds `35936 / 32 = 1123` at `s = 32`.
example : 35936 % 216 = 80 ∧ 80 ∈ rs := by decide
example : P ^ 20 % 35937 = 0 ∧ ph1 35936 ps = false ∧ ph2 35936 1 31 = false ∧
    ph2 35936 1 32 = true := by
  decide +kernel
example : ¬ (2).Full 35936 := by
  intro h
  have h3 : (3).Full 35937 := by
    intro p hp
    rw [show (35937 : ℕ) = 3 ^ 3 * 11 ^ 3 by norm_num,
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_prime_pow (by norm_num) Nat.prime_three,
      Nat.primeFactors_prime_pow (by norm_num) (by norm_num : Nat.Prime 11)] at hp
    simp only [Finset.mem_union, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> norm_num
  exact erdos_366_le_1000000 ⟨35936, by norm_num, by norm_num, h, h3⟩

-- `n = 12167 = 23³` (FC's `three_two` pair): `12168 = 2³·3²·13²` divides `P ^ 20`, and phase 1
-- finds `13 ∣ 12168` with `13³ ∤ 12168`.
example : P ^ 20 % 12168 = 0 ∧ ph1 12167 ps = true := by decide +kernel
example : ¬ ((3).Full 12167 ∧ (3).Full 12168) := fun h =>
  erdos_366_weaker_le_1000000 ⟨12167, by norm_num, by norm_num, h⟩

-- The filter alone: `1000002 = 2·3·166667` does not divide `P ^ 20` (the prime `166667` is
-- above `100`), so `good 1000001` holds without phase 1 or 2.
example : good 1000001 = true ∧ P ^ 20 % 1000002 ≠ 0 := by decide +kernel

/--
info: 'ErdosSwarm.Erdos366Small.erdos_366_le_1000000' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos366Small.erdos_366_le_1000000

/--
info: 'ErdosSwarm.Erdos366Small.erdos_366_weaker_le_1000000' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos366Small.erdos_366_weaker_le_1000000

end Erdos366

import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.NormNum.Prime

/-!
# A covering for the Browkin–Schinzel family in Erdős #418

Formal Conjectures attributes the noncototients `2 ^ (k + 1) * 509203` to
Browkin and Schinzel (1995). One ingredient is that `509203 * 2 ^ j - 1` is
composite. The six divisors below cover the exponents modulo 24, and each
divides `2 ^ 24 - 1`, so its congruence repeats every 24 exponents.
-/

namespace ErdosSwarm.Erdos418

theorem prime_509203 : Nat.Prime 509203 := by
  norm_num

private theorem covering_residues : ∀ r : Fin 24,
    ∃ p ∈ ([3, 5, 7, 13, 17, 241] : List ℕ), 2 ≤ p ∧ p ≤ 241 ∧
      2 ^ 24 ≡ 1 [MOD p] ∧ 509203 * 2 ^ (r : ℕ) ≡ 1 [MOD p] := by
  decide +kernel

/-- Every positive exponent gives a composite number in the covering. -/
theorem not_prime_509203_mul_two_pow_sub_one (j : ℕ) (hj : 1 ≤ j) :
    ¬ Nat.Prime (509203 * 2 ^ j - 1) := by
  obtain ⟨p, _, hp, hp_le, hperiod, hresidue⟩ :=
    covering_residues ⟨j % 24, Nat.mod_lt _ (by decide)⟩
  have hblocks : 2 ^ (24 * (j / 24)) ≡ 1 [MOD p] := by
    simpa only [pow_mul, one_pow] using hperiod.pow (j / 24)
  have h : 509203 * 2 ^ j ≡ 1 [MOD p] := calc
    509203 * 2 ^ j = (509203 * 2 ^ (j % 24)) * 2 ^ (24 * (j / 24)) := by
      rw [mul_assoc, ← pow_add, Nat.mod_add_div]
    _ ≡ 1 * 1 [MOD p] := hresidue.mul hblocks
    _ = 1 := rfl
  apply Nat.not_prime_of_dvd_of_lt h.symm.dvd' hp
  have hpow : 2 ^ 1 ≤ (2 : ℕ) ^ j := Nat.pow_le_pow_right (by decide) hj
  omega

end ErdosSwarm.Erdos418

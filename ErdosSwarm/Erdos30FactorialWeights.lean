import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Periodic
import Mathlib.NumberTheory.Divisors

/-!
# Periodic weights for signed factorial ratios

For each divisor `d` of `D`, the quotient `k / d` increases by `D / d` when `k`
increases by `D`. If these increments cancel in the weighted sum, every value
can be read from its residue modulo `D`.
-/

namespace ErdosSwarm.Erdos30

/-- Sum the natural quotients `k / d` with signed coefficients on the divisors of `D`. -/
def factorialWeight (D : ℕ) (c : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ d ∈ D.divisors, c d * (↑(k / d) : ℤ)

/-- The balance condition makes `D` a period of the factorial weight. -/
theorem factorialWeight_periodic {D : ℕ} {c : ℕ → ℤ} (hb : factorialWeight D c D = 0) :
    Function.Periodic (factorialWeight D c) D := by
  intro k
  calc
    factorialWeight D c (k + D) = factorialWeight D c k + factorialWeight D c D := by
      unfold factorialWeight
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun d hd => by
        rw [Nat.add_div_of_dvd_left (Nat.dvd_of_mem_divisors hd), Nat.cast_add, mul_add]
    _ = factorialWeight D c k := by rw [hb, add_zero]

/-- A balanced factorial weight at `k` is determined by `k % D`. -/
theorem factorialWeight_mod {D : ℕ} {c : ℕ → ℤ} (hb : factorialWeight D c D = 0) (k : ℕ) :
    factorialWeight D c (k % D) = factorialWeight D c k :=
  (factorialWeight_periodic hb).map_mod_nat k

end ErdosSwarm.Erdos30

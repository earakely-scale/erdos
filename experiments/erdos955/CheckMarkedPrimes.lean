import ErdosSwarm

/-! Root-import fixtures for the squarefree moment and its strict upper tail. -/

namespace CheckMarkedPrimes

open Finset ErdosSwarm.Erdos955

example (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (X : ℕ) (z : ℝ) :
    ∑ n ∈ Ioc 0 X, z ^ (P.filter (· ∣ n)).card =
      ∑ S ∈ P.powerset, (z - 1) ^ S.card * (↑(X / ∏ p ∈ S, p : ℕ) : ℝ) :=
  sum_pow_markedPrimeCount_eq P hP X z

example (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (X : ℕ) {z : ℝ} (hz : 1 ≤ z) :
    ∑ n ∈ Ioc 0 X, z ^ (P.filter (· ∣ n)).card ≤
      (X : ℝ) * ∏ p ∈ P, (1 + (z - 1) / p) :=
  sum_pow_markedPrimeCount_le P hP X hz

open scoped Classical in
example (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (X : ℕ) {z : ℝ} (hz : 1 < z) (H : ℝ) :
    (((Ioc 0 X).filter fun n => H < ((P.filter (· ∣ n)).card : ℝ)).card : ℝ) ≤
      (X : ℝ) * Real.exp ((z - 1) * (∑ p ∈ P, (p : ℝ)⁻¹) - H * Real.log z) :=
  card_markedPrimeCount_gt_le P hP X hz H

example (X : ℕ) (z : ℝ) :
    (∑ n ∈ Ioc 0 X, z ^ markedPrimeCount ∅ n) = X := by simp [markedPrimeCount]

example (P : Finset ℕ) (z : ℝ) :
    (∑ n ∈ Ioc 0 0, z ^ markedPrimeCount P n) = 0 := by simp

example (P : Finset ℕ) (X : ℕ) :
    (∑ n ∈ Ioc 0 X, (1 : ℝ) ^ markedPrimeCount P n) = X := by simp

private def marks : Finset ℕ := {2, 3, 5}

-- All subset products divide 30. Dropping 30 removes its weight 2³.
example : (∑ n ∈ Ioc 0 30, (2 : ℝ) ^ markedPrimeCount marks n) = 72 := by
  exact_mod_cast (show (∑ n ∈ Ioc 0 30, 2 ^ markedPrimeCount marks n) = 72 by decide +kernel)

example : (∑ n ∈ Ioc 0 29, (2 : ℝ) ^ markedPrimeCount marks n) = 64 := by
  exact_mod_cast (show (∑ n ∈ Ioc 0 29, 2 ^ markedPrimeCount marks n) = 64 by decide +kernel)

-- At the integer threshold 2, the strict tail retains just 30.
example : ((Ioc 0 30).filter fun n => 2 < markedPrimeCount marks n) = {30} := by decide +kernel
example : ((Ioc 0 29).filter fun n => 2 < markedPrimeCount marks n) = ∅ := by decide +kernel

#print axioms sum_pow_markedPrimeCount_eq
#print axioms sum_pow_markedPrimeCount_le
#print axioms card_markedPrimeCount_gt_le

end CheckMarkedPrimes

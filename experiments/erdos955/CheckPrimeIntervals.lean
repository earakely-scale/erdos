import ErdosSwarm

/-! Root-import checks for the uniform prime estimates in the divisor-window argument. -/

namespace CheckPrimeIntervals

open Finset ErdosSwarm.Erdos955
open scoped Nat.Prime

example : Real.log 4 < (7 / 5 : ℝ) := log_four_lt_seven_fifths

example :
    ∃ A : ℝ, 1 < A ∧
      ∀ U V : ℝ, A ≤ U → U ≤ V →
        let H := ∑ p ∈ (Ioc ⌊U⌋₊ ⌊V⌋₊).filter Nat.Prime, (1 : ℝ) / p
        (π ⌊V⌋₊ : ℝ) ≤ (7 / 5) * V / Real.log V ∧
        H ≤ (7 / 5) * (Real.log (Real.log V) - Real.log (Real.log U) + 1 / Real.log V) ∧
        H ≤ (7 / 5) * (1 + Real.log (V / U)) / Real.log U := by
  obtain ⟨A, hA, hπ, hH⟩ := exists_primeReciprocal_interval_bounds
  refine ⟨A, hA, fun U V hU hUV ↦ ⟨hπ V (hU.trans hUV), ?_⟩⟩
  simpa only [one_div] using hH U V hU hUV

example (U : ℝ) :
    (∑ p ∈ (Ioc ⌊U⌋₊ ⌊U⌋₊).filter Nat.Prime, (p : ℝ)⁻¹) = 0 := by simp

example {U V : ℝ} (hU : 0 ≤ U) (hUV : U ≤ V) (p : ℕ) :
    p ∈ (Ioc ⌊U⌋₊ ⌊V⌋₊).filter Nat.Prime ↔ (U < (p : ℝ) ∧ (p : ℝ) ≤ V) ∧ p.Prime := by
  rw [mem_filter, mem_Ioc, Nat.floor_lt hU, Nat.le_floor_iff (hU.trans hUV)]

-- The lower prime 5 is excluded and the upper prime 7 is included.
example : (∑ p ∈ (Ioc ⌊(5 : ℝ)⌋₊ ⌊(7 : ℝ)⌋₊).filter Nat.Prime, (1 : ℝ) / p) =
    1 / 7 := by
  simp only [Nat.floor_ofNat]
  rw [show (Ioc 5 7).filter Nat.Prime = {7} by decide +kernel]
  simp

-- Moving both endpoints off the integers gives the singleton prime interval (4.5, 5.5].
example : (∑ p ∈ (Ioc ⌊(9 / 2 : ℝ)⌋₊ ⌊(11 / 2 : ℝ)⌋₊).filter Nat.Prime, (1 : ℝ) / p) =
    1 / 5 := by
  rw [show ⌊(9 / 2 : ℝ)⌋₊ = 4 by norm_num, show ⌊(11 / 2 : ℝ)⌋₊ = 5 by norm_num,
    show (Ioc 4 5).filter Nat.Prime = {5} by decide +kernel]
  simp

example :
    let z := (101 / 100 : ℝ)
    (17 / 12) * Real.log z - (7 / 5) * (z - 1) ≥ 1 / 37875 :=
  primeDivisorCount_log_saving

#print axioms exists_primeReciprocal_interval_bounds
#print axioms primeDivisorCount_log_saving
#print axioms log_four_lt_seven_fifths

end CheckPrimeIntervals

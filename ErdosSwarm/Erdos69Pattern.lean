import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Tactic

/-!
# Signed shift patterns for Erdős problem 69

The two six-term patterns cancel complementary sets of directions. Repeating
them in consecutive blocks cancels the initial terms of the signed binary tail.
The cancellation directions follow the
[elementary six-term approach](https://github.com/plby/lean-proofs/blob/main/src/latest/ErdosProblems/Erdos69.lean).
-/

namespace ErdosSwarm.Erdos69

/-- The linear operator given by a finite integer combination of shifts. -/
def signedShifts {G : Type*} [AddCommGroup G] {ι : Type*} [Fintype ι]
    (c : ι → ℤ) (s : ι → ℤ) (f : ℤ → G) (x : ℤ) : G :=
  ∑ i, c i • f (x + s i)

/-- Two finite integer combinations of shifts commute. -/
theorem signedShifts_commute {G : Type*} [AddCommGroup G]
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (c : ι → ℤ) (s : ι → ℤ) (d : κ → ℤ) (t : κ → ℤ) :
    Function.Commute (signedShifts (G := G) c s) (signedShifts d t) := by
  intro f
  funext x
  simp only [signedShifts, Finset.smul_sum, smul_smul, add_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm, add_comm (s i) (t j)]

/-- Digits common to the two six-term signed patterns. -/
def patternDigit : Fin 6 → ℤ := ![0, 1, 2, 4, 5, 6]

/-- Signs common to the two six-term signed patterns. -/
def patternSign : Fin 6 → ℤ := ![1, -1, -1, 1, 1, -1]

/-- Offsets cancelling the first, second, and fourth directions. -/
def patternOffset124 : Fin 6 → ℤ := ![0, 4, 2, 10, 8, 12]

/-- Offsets cancelling the third, fifth, and sixth directions. -/
def patternOffset356 : Fin 6 → ℤ := ![0, 3, 12, 18, 27, 30]

theorem signedShifts_cancel_124 {G : Type*} [AddCommGroup G] (f : ℤ → G) (x j u v : ℤ)
    (hj : j - v = 1 ∨ j - v = 2 ∨ j - v = 4) :
    signedShifts patternSign (fun i ↦ u * ((j - v) * patternDigit i - patternOffset124 i))
      f x = 0 := by
  rcases hj with h | h | h
  all_goals rw [h]
  all_goals norm_num [signedShifts, patternSign, patternDigit, patternOffset124, Fin.sum_univ_succ]
  all_goals abel

theorem signedShifts_cancel_356 {G : Type*} [AddCommGroup G] (f : ℤ → G) (x j u v : ℤ)
    (hj : j - v = 3 ∨ j - v = 5 ∨ j - v = 6) :
    signedShifts patternSign (fun i ↦ u * ((j - v) * patternDigit i - patternOffset356 i))
      f x = 0 := by
  rcases hj with h | h | h
  all_goals rw [h]
  all_goals norm_num [signedShifts, patternSign, patternDigit, patternOffset356, Fin.sum_univ_succ]
  all_goals abel

/-- Combining both patterns cancels each of the first six shift directions. -/
theorem signedShifts_cancel_six {G : Type*} [AddCommGroup G] (f : ℤ → G) (x j u w v : ℤ)
    (hj0 : v < j) (hj6 : j ≤ v + 6) :
    signedShifts patternSign (fun i ↦ u * ((j - v) * patternDigit i - patternOffset124 i))
      (signedShifts patternSign (fun i ↦ w * ((j - v) * patternDigit i - patternOffset356 i)) f) x
      = 0 := by
  by_cases hj : j - v = 1 ∨ j - v = 2 ∨ j - v = 4
  · exact signedShifts_cancel_124 _ _ _ _ _ hj
  · rw [signedShifts_commute (G := G) patternSign _ patternSign _]
    exact signedShifts_cancel_356 _ _ _ _ _ (by omega)

end ErdosSwarm.Erdos69

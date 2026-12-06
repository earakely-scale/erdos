import ErdosSwarm

/-! # Strict cutoff and density checks for untouchables in an exact gcd class -/

namespace CheckUntouchableGcd

open ErdosSwarm.Erdos955 Finset
open Erdos955 (s)
open scoped ArithmeticFunction.sigma Classical

example {M d : ℕ} (hM : 0 < M) (hs : 0 < s d) (X : ℕ) :
    ((range X).filter (fun y => M.gcd y = d ∧ ∃ n, Even n ∧ s n = y)).card ≤
      ((range X).filter (fun k => (M / d).Coprime k ∧ k * s d < X)).card +
      ((range (2 * X)).filter (fun n => ¬M ∣ σ 1 n)).card := by
  convert! card_evenAliquotGcdClass_lt_le hM hs X using 2
  exact filter_congr fun _ _ => Iff.rfl

example {M d : ℕ} (hM : 0 < M) (hdM : d ∣ M) (he : Even d) (hab : d < s d) :
    ((M / d).totient : ℝ) / M * (1 - (d : ℝ) / s d) ≤
      {y : ℕ | M.gcd y = d ∧ y.IsUntouchable}.lowerDensity :=
  le_lowerDensity_untouchable_gcdClass hM hdM he hab

example (M d : ℕ) :
    ((range 0).filter (· ∈ evenAliquotGcdClass M d)).card = 0 ∧
      (coprimeCofactorsBelow (M / d) (s d) 0).card +
        ((range (2 * 0)).filter (fun n => ¬M ∣ σ 1 n)).card = 0 := by
  simp [coprimeCofactorsBelow]

-- For d = M, zero is a cofactor. For M/d = 5, it is excluded.
example : coprimeCofactorsBelow (12 / 12) (s 12) 1 = {0} ∧
    coprimeCofactorsBelow (60 / 12) (s 12) 1 = ∅ := by decide +kernel

-- The cofactor 2 enters just after its scaled value 32.
example : coprimeCofactorsBelow (60 / 12) (s 12) 32 = {1} ∧
    coprimeCofactorsBelow (60 / 12) (s 12) 33 = {1, 2} := by decide +kernel

-- The represented output s(24) = 36 enters the class count at X = 37.
example : 36 ∉ (range 36).filter (· ∈ evenAliquotGcdClass 60 12) ∧
    36 ∈ (range 37).filter (· ∈ evenAliquotGcdClass 60 12) := by
  have hy : 36 ∈ evenAliquotGcdClass 60 12 := ⟨by decide, 24, by decide, by decide +kernel⟩
  simp [hy]

example : (1 / 48 : ℝ) ≤ {y : ℕ | (12 : ℕ).gcd y = 12 ∧ y.IsUntouchable}.lowerDensity := by
  convert le_lowerDensity_untouchable_gcdClass (M := 12) (d := 12) (by decide) (by decide)
    (by decide) (by rw [Erdos955.s_twelve]; decide) using 1
  norm_num [Erdos955.s_twelve]

example : (1 / 60 : ℝ) ≤ {y : ℕ | (60 : ℕ).gcd y = 12 ∧ y.IsUntouchable}.lowerDensity := by
  convert le_lowerDensity_untouchable_gcdClass (M := 60) (d := 12) (by decide) (by decide)
    (by decide) (by rw [Erdos955.s_twelve]; decide) using 1
  norm_num [Erdos955.s_twelve, show Nat.totient 5 = 4 by decide]

example : (1 / 135 : ℝ) ≤ {y : ℕ | (60 : ℕ).gcd y = 60 ∧ y.IsUntouchable}.lowerDensity := by
  have hs : s 60 = 108 := by decide +kernel
  convert le_lowerDensity_untouchable_gcdClass (M := 60) (d := 60) (by decide) (by decide)
    (by decide) (by rw [hs]; decide) using 1
  norm_num [hs]

#print axioms card_evenAliquotGcdClass_lt_le
#print axioms le_lowerDensity_untouchable_gcdClass

end CheckUntouchableGcd

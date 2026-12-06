import ErdosSwarm

/-! Root-import checks for square-divisor loss along aliquot orbits. -/

namespace CheckSquareDivisorLoss

open ErdosSwarm.Erdos955
open _root_.Erdos955 (s)

private abbrev loss (k : ℕ) : Set ℕ :=
  {n | ∃ j ≤ k, ∃ d : ℕ, d ^ 2 ∣ n ∧ ¬ d ^ 2 ∣ s^[j] n}

private abbrev squareBases (n : ℕ) : Set ℕ := {d | d ^ 2 ∣ n}

example (Y k : ℕ) :
    HasBuckDensityZero {n : ℕ | ∃ j ≤ k, ∃ d : ℕ, 0 < d ∧ d ≤ Y ∧
      ¬ (d ∈ squareBases n ↔ d ∈ squareBases (s^[j] n))} :=
  hasBuckDensityZero_bounded_square_divisor_disagreement Y k

example {Y : ℕ} (hY : 0 < Y) : {n : ℕ | ∃ d > Y, d ^ 2 ∣ n}.upperDensity ≤ 1 / (Y : ℝ) :=
  upperDensity_large_square_divisors_le hY

example (k : ℕ) :
    {n : ℕ | ∃ j ≤ k, ∃ d ∈ squareBases n, d ∉ squareBases (s^[j] n)}.HasDensity 0 :=
  hasDensity_zero_aliquot_square_divisor_loss k

example (k : ℕ) : {n : ℕ | ¬ Squarefree n ∧ ∃ j ≤ k, Squarefree (s^[j] n)}.HasDensity 0 :=
  hasDensity_zero_aliquot_squarefree_visit_of_not_squarefree k

example : loss 0 = ∅ := by
  ext n
  simp [loss]

example (Y k : ℕ) : (∃ d > Y, d ^ 2 ∣ 0) ∧ 0 ∉ loss k := by
  refine ⟨⟨Y + 1, Nat.lt_succ_self _, dvd_zero _⟩, ?_⟩
  rintro ⟨j, _, d, _, hd⟩
  rw [Function.iterate_fixed (show s 0 = 0 by decide) j] at hd
  exact hd (dvd_zero _)

example : (∃ d > 5, d ^ 2 ∣ 36) ∧ ¬ (∃ d > 6, d ^ 2 ∣ 36) := by
  refine ⟨⟨6, by decide, by decide⟩, ?_⟩
  rintro ⟨d, hd, hdiv⟩
  have hle := Nat.le_of_dvd (by decide : 0 < 36) hdiv
  have hmin := Nat.pow_le_pow_left (show 7 ≤ d from hd) 2
  omega

example : s 4 = 3 ∧ 4 ∈ loss 1 ∧ ¬ Squarefree 4 ∧ Squarefree (s 4) := by
  have hs : s 4 = 3 := by decide
  refine ⟨hs, ⟨1, le_rfl, 2, by decide, by decide⟩, by decide, ?_⟩
  rw [hs]
  exact Nat.prime_three.squarefree

example : s 10 = 8 ∧ Squarefree 10 ∧ ¬ ((2 : ℕ) ^ 2 ∣ 10) ∧ (2 : ℕ) ^ 2 ∣ s 10 := by
  have hsf : Squarefree (2 * 5 : ℕ) := (Nat.squarefree_mul (by decide : Nat.Coprime 2 5)).mpr
    ⟨Nat.prime_two.squarefree, (by decide : Nat.Prime 5).squarefree⟩
  exact ⟨by decide, hsf, by decide, by decide⟩

#print axioms hasBuckDensityZero_bounded_square_divisor_disagreement
#print axioms upperDensity_large_square_divisors_le
#print axioms hasDensity_zero_aliquot_square_divisor_loss
#print axioms hasDensity_zero_aliquot_squarefree_visit_of_not_squarefree

end CheckSquareDivisorLoss

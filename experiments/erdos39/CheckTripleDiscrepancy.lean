import ErdosSwarm

/-! # Deficient windows, with and without clearing the denominators -/

open Finset ErdosSwarm.Erdos39

example (S : Finset ℕ) (hs : 0 < S.card) (m : ℕ) (hm : 0 < m) :
    ∃ W ⊆ Icc 1 (10000 * m),
      m * (10 ^ 10 * windowCount S W + S.card ^ 3) < 10 ^ 6 * W.card * S.card ^ 3 :=
  exists_deficient_window S hs m hm

example (S : Finset ℕ) (hs : 0 < S.card) (m : ℕ) (hm : 0 < m) :
    ∃ W ⊆ Icc 1 (10000 * m), (windowCount S W : ℝ) / S.card ^ 3 + 1 / 10 ^ 10 <
      (W.card : ℝ) / (10000 * m) := by
  obtain ⟨W, h, e⟩ := exists_deficient_window S hs m hm
  refine ⟨W, h, ?_⟩
  have he : (m : ℝ) * (10 ^ 10 * windowCount S W + (S.card : ℝ) ^ 3) <
      10 ^ 6 * W.card * (S.card : ℝ) ^ 3 := by exact_mod_cast e
  field_simp
  linarith only [he]

#print axioms exists_deficient_window

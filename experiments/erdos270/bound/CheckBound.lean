import ErdosSwarm

/-! Check the upper bound for the Erdős #270 series through the library root. -/

example (f : ℕ → ℕ) (hf : ∀ n, 2 ≤ f n) : Erdos270.series f ≤ 1 / 2 :=
  ErdosSwarm.Erdos270Bound.series_le_half f hf

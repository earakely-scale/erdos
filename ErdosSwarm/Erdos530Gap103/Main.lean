import ErdosSwarm.Erdos530Gap103.Assembly

/-!
# The 102/103 upper bound for Erdős #530

For `N ≥ 2 ^ 720`, the largest Sidon subset size guaranteed in every `N`-element
set of reals is strictly less than `(102 / 103) * Real.sqrt N`.

`Assembly.lean` proves the bound from eight inputs; here each input is the theorem of
its own module, so the result is unconditional. The paper proof is the `1/32` row of
`experiments/erdos530/upper-new-cover/NOTES.md`. The smaller thresholds of that note and its
other rows are not formalised here.
-/

namespace ErdosSwarm.Erdos530Gap103

/-- The eight estimates used by `visible_gap_103_of_inputs`, each from its own module:
`Incidence`, `Charging` (two), `SeedLower`, `InitialRow`, `Census`, `Recorded` and
`Parameters`. -/
theorem inputs : Inputs where
  incidences := @incidence
  charging := @second_occurrence
  energy := @missing_energy
  lower := @seed_lower
  initial := @exceptional_card_32
  census := leaf_census
  count := @leaf_count
  entropy := @entropy_and_error_103

/-- The finite Sidon upper bound for the real-set function `Erdos530FC.ell`:
ℓ(N) < (102/103)·√N for every N ≥ 2^720. -/
theorem visible_gap_103 :
    ∀ N : ℕ, 2 ^ 720 ≤ N → (Erdos530FC.ell N : ℝ) < (102 / 103) * Real.sqrt N :=
  visible_gap_103_of_inputs inputs

end ErdosSwarm.Erdos530Gap103

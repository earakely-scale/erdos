import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Average degree at the seed-graph pruning cutoff

In §1 of `experiments/erdos530/upper-slope/NOTES.md`, `a` counts ordered
adjacent pairs among the `u` live vertices. The collision estimate from
`SeedFacts.collisions` bounds their average degree once `4 * M ≤ h * u`.
-/

namespace ErdosSwarm.Erdos530Gap94

/-- At the pruning cutoff, the average degree is at least `h ^ 2 * u / (4 * M)`. -/
theorem seed_average_degree_lower {M h u a : ℝ}
    (hM : 0 < M) (hu : 0 < u) (hcut : 4 * M ≤ h * u)
    (hcoll : h ^ 2 * u ^ 2 ≤ 2 * M * (h * u + a)) :
    h ^ 2 * u / (4 * M) ≤ a / u := by
  have hM4 : 0 < 4 * M := by linarith
  have hhu : 0 ≤ h * u := hM4.le.trans hcut
  apply (div_le_div_iff₀ hM4 hu).2
  nlinarith only [hcoll, mul_le_mul_of_nonneg_right hcut hhu]

end ErdosSwarm.Erdos530Gap94

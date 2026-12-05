import ErdosSwarm.Erdos530Gap75.Assembly
import ErdosSwarm.Erdos530Gap75.Charging
import ErdosSwarm.Erdos530Gap75.Cover
import ErdosSwarm.Erdos530Gap75.Energy
import ErdosSwarm.Erdos530Gap75.GridLower
import ErdosSwarm.Erdos530Gap75.Parameters
import ErdosSwarm.Erdos530Gap78.Refined
import ErdosSwarm.Erdos530Gap78.WindowTransfer

/-!
# The 74/75 upper bound for Erdős #530

The grid certificate at `R = 32` supplies an allocation for the cover with
`K = 2999/500`. The pair tail for this cover and the graph estimates from the
77/78 proof give the bound for `N ≥ 2^720`. The cover and deletion argument are
described in `experiments/erdos530/upper-smaller-k3/NOTES.md`, Theorem 1 and §4.
-/

namespace ErdosSwarm.Erdos530Gap75

open ErdosSwarm.Erdos530Gap78 (indepTail_holds refined_count refined_leaf graphSize96_holds)

/-- The certified allocation gives the two-stage Sidon cover with `K = 2999/500`. -/
theorem cover75 : Cover75 := by
  obtain ⟨P, hP⟩ := grid_lower
  exact cover_of_inputs (charging P) missing_energy (seed_lower_of_grid hP)

set_option exponentiation.threshold 1024 in
/-- For every `N ≥ 2^720`, the largest Sidon subset size guaranteed in every
`N`-element set of reals is strictly less than `(74/75)·√N`. -/
theorem visible_gap_75_720 :
    ∀ N : ℕ, 2 ^ 720 ≤ N → (Erdos530FC.ell N : ℝ) < (74 / 75) * Real.sqrt N :=
  visible_gap_75_720_of_parts cover75 indepTail_holds @refined_count @refined_leaf
    graphSize96_holds pair_tail_75

end ErdosSwarm.Erdos530Gap75

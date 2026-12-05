import ErdosSwarm.Erdos530Gap75.FixedCover
import ErdosSwarm.Erdos530Gap75.Main75
import ErdosSwarm.Erdos530Gap75.Parameters512
import ErdosSwarm.Erdos530Gap78.Main78

/-!
# The 74/75 upper bound for Erdős #530 at `N ≥ 2^512`

The certified allocation at `R = 32` and the fixed-level one-pass cover of
`experiments/erdos530/upper-fixed-level/NOTES.md` (Theorem 1; `FixedLevel.lean`,
`FixedCover.lean`) give `Cover75At512`. With the pair tail at `√M ≥ 2^256`
(`Parameters512.lean`), the graph estimates of the 77/78 proof and the assembly
`visible_gap_75_of_parts`, this lowers the threshold of `visible_gap_75_720` from `2^720` to
`2^512`. The deletion argument is `experiments/erdos530/upper-smaller-k3/NOTES.md` §4.

This is a bound on `ℓ(N)`; it is not the Formal Conjectures statement of problem 530.
-/

namespace ErdosSwarm.Erdos530Gap75

open ErdosSwarm.Erdos530Gap78 (indepTail_holds refined_count refined_leaf graphSize96_holds)

/-- The cover at `√M ≥ 2^256`: at most `exp(outerRate·√M)` containers of width `1 + Kτ`,
from the certified allocation and the fixed-level refinement. -/
theorem cover75At512 : Cover75At512 := by
  obtain ⟨P, hP⟩ := grid_lower
  exact FixedLevel.fixed_level_cover (charging P) missing_energy (seed_lower_of_grid hP)

set_option exponentiation.threshold 1024 in
/-- For every `N ≥ 2^512`, the largest Sidon subset size guaranteed in every
`N`-element set of reals is strictly less than `(74/75)·√N`. -/
theorem visible_gap_75 :
    ∀ N : ℕ, 2 ^ 512 ≤ N → (Erdos530FC.ell N : ℝ) < (74 / 75) * Real.sqrt N :=
  fun N hN =>
    visible_gap_75_of_parts cover75At512 indepTail_holds @refined_count @refined_leaf
      graphSize96_holds pair_tail_75_512 N hN

end ErdosSwarm.Erdos530Gap75

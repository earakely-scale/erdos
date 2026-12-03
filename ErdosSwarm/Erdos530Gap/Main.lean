import ErdosSwarm.Erdos530Gap.Assembly

/-!
# An explicit upper bound for Erdős #530

For `N ≥ 2 ^ 512`, the largest Sidon subset size guaranteed in every `N`-element
set of reals is strictly less than `(1199 / 1200) * Real.sqrt N`.
-/

namespace ErdosSwarm.Erdos530Gap

/-- The eight estimates used by `visible_gap_of_inputs`. -/
theorem inputs : Inputs where
  collisions := @signed_collision_le
  comparison := @window_comparison
  margin := @row_margin
  sampling := @exists_fingerprint_of_few_exceptions
  path := refinement_path
  accounting := refinement_accounting
  kernel := exists_deletion_kernel
  concentration := @bernoulli_card_hoeffding

/-- The finite Sidon upper bound for the real-set function `Erdos530FC.ell`. -/
theorem visible_gap :
    ∀ N : ℕ, 2 ^ 512 ≤ N → (Erdos530FC.ell N : ℝ) < (1199 / 1200) * Real.sqrt N :=
  visible_gap_of_inputs inputs

end ErdosSwarm.Erdos530Gap

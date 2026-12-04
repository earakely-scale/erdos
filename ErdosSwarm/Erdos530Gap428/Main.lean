import ErdosSwarm.Erdos530Gap428.Assembly

/-!
# The 427/428 upper bound for Erdős #530

For `N ≥ 2 ^ 362`, the largest Sidon subset size guaranteed in every `N`-element
set of reals is strictly less than `(427 / 428) * Real.sqrt N`.

`Assembly.lean` proves the bound from eight inputs; here each input is the theorem of
its own module, so the result is unconditional.
-/

namespace ErdosSwarm.Erdos530Gap428

/-- The eight estimates used by `visible_gap_428_of_inputs`, each from its own module:
`Coin`, `SignedCount`, `WindowEnergy`, `WindowDuality`, `WindowInterpolation`,
`GridConvolution`, `RowCertificate` and `Parameters`. -/
theorem inputs : Inputs where
  pairs := fair_coin_pair
  count := @cut_collision_le
  missingBudget := @missing_energy_le
  duality := @tent_dual
  interpolation := @interpolate_grid
  convolution := grid_convolution
  certificate := row_certificate
  entropy := @entropy_and_error

/-- The finite Sidon upper bound for the real-set function `Erdos530FC.ell`:
ℓ(N) < (427/428)·√N for every N ≥ 2^362. -/
theorem visible_gap_428 :
    ∀ N : ℕ, 2 ^ 362 ≤ N → (Erdos530FC.ell N : ℝ) < (427 / 428) * Real.sqrt N :=
  visible_gap_428_of_inputs inputs

end ErdosSwarm.Erdos530Gap428

import ErdosSwarm.Erdos530Gap.Data

/-!
# Parameters of the squared-marginal bound for Erdős #530

The outer cover and final refinement use the same host, target, window error and
outer-cover cost in the finite row at retention `1/64`.
-/

namespace ErdosSwarm.Erdos530Marginal

open Finset ErdosSwarm.Erdos530Gap

noncomputable section

/-- The target density `k`: `k² < (41/50)² q`, and `k − (1 + ε)√d(q) > 3·10⁻⁴` (the gap `g`). -/
def kappa : ℝ := 1024 / 10000
/-- The window error `ε` of (5) at the width `W = ⌈ε M⌉`. -/
def eps : ℝ := 1 / 10 ^ 8

abbrev m (M : ℕ) : ℝ := Real.sqrt M
def LargeHost (M : ℕ) : Prop := (2 : ℝ) ^ 512 ≤ m M

/-- The forbidden Sidon size `⌈k m⌉`. -/
def target (M : ℕ) : ℕ := seedSize M (1 - kappa)

/-- Log count of the outer cover at seed density `1/10` (upper-slope §5 (12)). -/
def outerCost (M : ℕ) : ℝ := m M ^ (7 / 8 : ℝ) * (74 + 12 * 24 + (81 / 4 + 3 * 24 / 2) *
  Real.log (m M))

end

end ErdosSwarm.Erdos530Marginal

import ErdosSwarm.Erdos530Marginal.EndpointWeight
import ErdosSwarm.Erdos530Marginal.Row

/-!
# Terminal packing and record budgets for the marginal row of Erdős #530

The bound on a surviving target uses both estimates for each leaf of the final refinement.
-/

namespace ErdosSwarm.Erdos530Marginal

open Finset ErdosSwarm.Erdos530Gap

/-- B. The terminal budget at the final level `L = ⌈m^(1/8)⌉`: every leaf of Gap93's
final refinement of a `24 m` container has `TerminalPacking` with
`(|U| + 2V + D)/M < ε²` (upper-push "Explicit finite rows"; Gap93 `final_rules`,
`incidence_packing`). -/
def TerminalBudget : Prop :=
  ∀ {M : ℕ}, LargeHost M → ∀ {C : Finset ℕ}, C ⊆ host M → (C.card : ℝ) ≤ 24 * m M →
    ∀ P ∈ Erdos530Gap93.leavesT C (Erdos530Gap93.Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
      ∃ V D : ℝ, TerminalPacking M P.graph P.live V D ∧
        ((P.live.card : ℝ) + 2 * V + D) / M < eps ^ 2 ∧
        (P.fixed.card : ℝ) ≤ 12 * 24 / m M ^ (1 / 8 : ℝ) * m M

end ErdosSwarm.Erdos530Marginal

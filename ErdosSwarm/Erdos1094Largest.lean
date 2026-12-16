import ErdosSwarm.Erdos1094Small

/-!
# The largest listed exception to Erdős problem 1094

`iff_mem_exceptions` classifies the exceptional pairs with `n ≤ 1000`. At its last
entry `(284, 28)`, the threshold `max (284 / 28) 28` equals `28`.
-/

namespace ErdosSwarm.Erdos1094Small

/-- For the largest listed exception `(284, 28)`, `C(284, 28)` has no prime factor `≤ 28`. -/
theorem minFac_choose_284_28 : 28 < (Nat.choose 284 28).minFac := by
  have hmem : (284, 28) ∈ exceptions := by decide
  exact ((iff_mem_exceptions (by decide : 284 ≤ 1000)).2 hmem).2.2

end ErdosSwarm.Erdos1094Small

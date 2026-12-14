import ErdosSwarm

/-!
# Fixture for `ErdosSwarm.Erdos647Small`

FC `647.lean`, `erdos_647`, restated token for token and checked against its `type_of%` by `rfl`.
The theorem then rules out every witness `24 < n ≤ 100000`, a few values of the `τ` lower bound
and one witness are evaluated, and the axioms are pinned.
-/

namespace Erdos647

open Filter ArithmeticFunction.sigma

example : (type_of% Erdos647.erdos_647) = ∃ n > 24, ⨆ m : Fin n, m + σ 0 m ≤ n + 2 := rfl

example : ¬ ∃ n > 24, n ≤ 100000 ∧ ⨆ m : Fin n, m + σ 0 m ≤ n + 2 :=
  ErdosSwarm.Erdos647Small.erdos_647_le_100000

-- The bound is exact on `24 = 2³·3` and on `720720 = 2⁴·3²·5·7·11·13`, and it counts a
-- leftover prime factor `> 23` as `2`: `dl P 58 = 4` (`58 = 2·29`) but `dl P 841 = 2` (`29²`).
example : ErdosSwarm.Erdos647Small.dl ErdosSwarm.Erdos647Small.P 24 = 8 := by decide
example : ErdosSwarm.Erdos647Small.dl ErdosSwarm.Erdos647Small.P 720720 = 240 := by decide
example : ErdosSwarm.Erdos647Small.dl ErdosSwarm.Erdos647Small.P 58 = 4 := by decide
example : ErdosSwarm.Erdos647Small.dl ErdosSwarm.Erdos647Small.P 841 = 2 := by decide

-- `n = 25` is ruled out by `m = 24`: `24 + τ(24) = 32 ≥ 28`.
example : 25 + 3 ≤ 24 + σ 0 24 := by
  have := ErdosSwarm.Erdos647Small.dl_le _ ErdosSwarm.Erdos647Small.P_prime 24 (by norm_num)
  have h : ErdosSwarm.Erdos647Small.dl ErdosSwarm.Erdos647Small.P 24 = 8 := by decide
  omega

/-- info: 'ErdosSwarm.Erdos647Small.erdos_647_le_100000' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos647Small.erdos_647_le_100000

end Erdos647

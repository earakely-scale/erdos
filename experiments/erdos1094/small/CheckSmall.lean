import ErdosSwarm

/-!
# Fixture for `ErdosSwarm.Erdos1094Small`

FC `1094.lean`, `erdos_1094`, restated token for token and checked against its `type_of%` by
`rfl`. The two theorems are then applied to the FC set, the checker is evaluated on an exception
and on a non-exception, and the axioms are pinned.
-/

namespace Erdos1094

open scoped Nat

example : (type_of% Erdos1094.erdos_1094) =
    {(n, k) : ℕ × ℕ | 0 < k ∧ 2 * k ≤ n ∧ (n.choose k).minFac > max (n / k) k}.Finite := rfl

example :
    {(n, k) : ℕ × ℕ | 0 < k ∧ 2 * k ≤ n ∧ (n.choose k).minFac > max (n / k) k} ∩
        {p | p.1 ≤ 1000} =
      {(7, 3), (13, 4), (14, 4), (23, 5), (44, 8), (46, 10), (47, 10), (47, 11), (62, 6),
        (74, 10), (94, 10), (95, 10), (241, 16), (284, 28)} :=
  ErdosSwarm.Erdos1094Small.erdos_1094_inter_le_1000

example : (type_of% Erdos1094.erdos_1094) ↔
    ({(n, k) : ℕ × ℕ | 0 < k ∧ 2 * k ≤ n ∧ (n.choose k).minFac > max (n / k) k} ∩
      {p | 1000 < p.1}).Finite :=
  ErdosSwarm.Erdos1094Small.erdos_1094_iff_gt_1000

-- `C(7, 3) = 35 = 5·7` has no divisor in `[2, max (7 / 3) 3] = [2, 3]`; `C(8, 3) = 56` is even.
example : ErdosSwarm.Erdos1094Small.okPair 7 3 35 = true := by decide
example : ErdosSwarm.Erdos1094Small.small 35 3 = false := by decide
example : ErdosSwarm.Erdos1094Small.okPair 8 3 56 = true := by decide
-- A wrong value of `C(n, k)` is caught: `33 = 3·11` would make `(7, 3)` look like no exception.
example : ErdosSwarm.Erdos1094Small.okPair 7 3 33 = false := by decide
-- The largest known exception, `(284, 28)`, is a hit of the module's own scan.
example : (284, 28) ∈ ErdosSwarm.Erdos1094Small.exceptions := by decide

/-- info: 'ErdosSwarm.Erdos1094Small.erdos_1094_inter_le_1000' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos1094Small.erdos_1094_inter_le_1000

/-- info: 'ErdosSwarm.Erdos1094Small.erdos_1094_iff_gt_1000' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos1094Small.erdos_1094_iff_gt_1000

end Erdos1094

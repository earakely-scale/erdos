import ErdosSwarm

/-!
# Fixture for `ErdosSwarm.Erdos373Suranyi`

FC `373.lean`, `erdos_373.variants.suranyi`, restated token for token and checked against its
`type_of%` by `rfl`. The two theorems are then applied to the FC set, the checkers are evaluated
on the solution `(10, 7, 6)`, on a prime stop and on a wrong value, and the axioms are pinned.
-/

namespace Erdos373

open scoped Nat

example : (type_of% Erdos373.erdos_373.variants.suranyi) =
    ({(n, a, b) : ℕ × ℕ × ℕ | n ! = a ! * b ! ∧ 1 < n ∧ 1 < a ∧ 1 < b ∧ b ≤ a ∧ a + 1 ≠ n}
      = {(10, 7, 6)}) := rfl

example :
    {(n, a, b) : ℕ × ℕ × ℕ | n ! = a ! * b ! ∧ 1 < n ∧ 1 < a ∧ 1 < b ∧ b ≤ a ∧ a + 1 ≠ n} ∩
        {x | x.1 ≤ 10000} = {(10, 7, 6)} :=
  ErdosSwarm.Erdos373Suranyi.erdos_373_suranyi_inter_le_10000

example : (type_of% Erdos373.erdos_373.variants.suranyi) ↔
    {(n, a, b) : ℕ × ℕ × ℕ | n ! = a ! * b ! ∧ 1 < n ∧ 1 < a ∧ 1 < b ∧ b ≤ a ∧ a + 1 ≠ n} ∩
      {x | 10000 < x.1} = ∅ :=
  ErdosSwarm.Erdos373Suranyi.erdos_373_suranyi_iff_gt_10000

-- At `n = 10` with the prime `p = 7`: `a = 8` (`Q = 90`) and `a = 7` (`Q = 720 = 6!`), which
-- passes only because of the allowed triple; at `n = 11` the same `Q = 720` at `a = 7` is
-- rejected.
example : ErdosSwarm.Erdos373Suranyi.scanB 10 7 20 8 90 1 1 = true := by decide
example : ErdosSwarm.Erdos373Suranyi.scanB 10 7 20 7 720 1 1 = true := by decide
example : ErdosSwarm.Erdos373Suranyi.scanB 11 7 22 7 720 1 1 = false := by decide
-- A wrong `Q` (here `n = 11`, `a = 9` with `11! / 9! = 110` replaced by `720`) would be caught.
example : ErdosSwarm.Erdos373Suranyi.scanB 11 7 22 9 720 1 1 = false := by decide
example : ErdosSwarm.Erdos373Suranyi.checkN 11 7 = true := by decide
example : ErdosSwarm.Erdos373Suranyi.isPrimeTD 7 = true := by decide
example : ErdosSwarm.Erdos373Suranyi.isPrimeTD 9 = false := by decide
example : ErdosSwarm.Erdos373Suranyi.primesIn 3 11 = [3, 5, 7, 11, 13] := by decide
example : ErdosSwarm.Erdos373Suranyi.chunk 2 13 = true := by decide
-- The walk must reach `top`.
example : ErdosSwarm.Erdos373Suranyi.walk 14 [2, 3, 5, 7, 11, 13] = false := by decide

/-- info: 'ErdosSwarm.Erdos373Suranyi.erdos_373_suranyi_inter_le_10000' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos373Suranyi.erdos_373_suranyi_inter_le_10000

/-- info: 'ErdosSwarm.Erdos373Suranyi.erdos_373_suranyi_iff_gt_10000' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos373Suranyi.erdos_373_suranyi_iff_gt_10000

end Erdos373

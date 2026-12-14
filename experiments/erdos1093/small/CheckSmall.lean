import ErdosSwarm

/-!
# Fixture for `ErdosSwarm.Erdos1093Small`

FC `1093.lean`, `erdos_1093.parts.ii`, restated token for token and checked against its
`type_of%` by `rfl`. The two theorems are then applied to the FC set, the checker is evaluated on
a hit and on non-hits, and the axioms are pinned.
-/

namespace Erdos1093

open Finset Nat

example : (type_of% Erdos1093.erdos_1093.parts.ii) =
    {x : ℕ × ℕ | let k := x.1; let n := x.2; 2 * k ≤ n ∧ deficiency n k > 1 ∧
      ∀ p, p.Prime → (p ∣ choose n k) → k < p}.Finite := rfl

example :
    {x : ℕ × ℕ | let k := x.1; let n := x.2; 2 * k ≤ n ∧ deficiency n k > 1 ∧
      ∀ p, p.Prime → (p ∣ choose n k) → k < p} ∩ {x | x.2 ≤ 1000} =
      {(8, 44), (10, 46), (10, 47), (11, 47), (10, 74), (12, 174), (14, 239), (16, 241),
        (28, 284)} :=
  ErdosSwarm.Erdos1093Small.erdos_1093_parts_ii_inter_le_1000

example : (type_of% Erdos1093.erdos_1093.parts.ii) ↔
    ({x : ℕ × ℕ | let k := x.1; let n := x.2; 2 * k ≤ n ∧ deficiency n k > 1 ∧
      ∀ p, p.Prime → (p ∣ choose n k) → k < p} ∩ {x | 1000 < x.2}).Finite :=
  ErdosSwarm.Erdos1093Small.erdos_1093_parts_ii_iff_gt_1000

-- `(8, 44)`: `44, 43, …, 37` has the 8-smooth members `42 = 2·3·7` and `40 = 2³·5`, so the
-- deficiency is 2, and `C(44, 8) = 177232627 = 11·13·19·37·41·43` has no prime factor `≤ 8`.
example : ErdosSwarm.Erdos1093Small.defB 44 8 = 2 := by decide
example : ErdosSwarm.Erdos1093Small.okPair 44 8 (Nat.choose 44 8) = true := by decide +kernel
-- `(7, 44)`: `C(44, 7) = 38320568 = 2³·11·13·19·41·43` is even, so `(7, 44)` is no hit, and
-- `okPair` agrees.
example : ErdosSwarm.Erdos1094Small.small (Nat.choose 44 7) 7 = true := by decide +kernel
example : ErdosSwarm.Erdos1093Small.okPair 44 7 (Nat.choose 44 7) = true := by decide +kernel
-- A wrong value of `C(n, k)` is caught: `177232627 * 2` would make `(8, 44)` look like no hit.
example : ErdosSwarm.Erdos1093Small.okPair 44 8 (2 * Nat.choose 44 8) = false := by decide +kernel
-- `deficiency` agrees with the computable `defB`.
example : deficiency 44 8 = 2 := by
  rw [ErdosSwarm.Erdos1093Small.deficiency_eq]; decide

/-- info: 'ErdosSwarm.Erdos1093Small.erdos_1093_parts_ii_inter_le_1000' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos1093Small.erdos_1093_parts_ii_inter_le_1000

/-- info: 'ErdosSwarm.Erdos1093Small.erdos_1093_parts_ii_iff_gt_1000' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos1093Small.erdos_1093_parts_ii_iff_gt_1000

end Erdos1093

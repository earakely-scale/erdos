import ErdosSwarm

/-! Check the #1074 `PillaiPrimes_init` result: FC 1074.lean:128-129 restated token for token and
proved from the Results export, two memberships derived from the finite iff, and the axioms. -/

open Erdos1074
open scoped Nat
open Nat

-- FC 1074.lean:128-129, token for token.
example :
    nth PillaiPrimes '' (Set.Icc 0 5) = {23, 29, 59, 61, 67, 71} :=
  ErdosSwarm.Results.erdos_1074_variants_PillaiPrimes_init

-- The same via `type_of%`, from the module and from Results.
example : type_of% @_root_.Erdos1074.erdos_1074.variants.PillaiPrimes_init :=
  ErdosSwarm.Erdos1074.pillaiPrimes_init
example : type_of% @_root_.Erdos1074.erdos_1074.variants.PillaiPrimes_init :=
  ErdosSwarm.Results.erdos_1074_variants_PillaiPrimes_init

-- `2` is not a Pillai prime, and `71` is one, both read off the iff below `72`.
example : 2 ∉ PillaiPrimes := by
  rw [ErdosSwarm.Erdos1074.mem_pillaiPrimes_iff_of_lt (by norm_num)]
  decide
example : 71 ∈ PillaiPrimes := by
  rw [ErdosSwarm.Erdos1074.mem_pillaiPrimes_iff_of_lt (by norm_num)]
  decide

-- The bounded form with Chowla's witness `m = 14 < 23`: `23 % 14 ≠ 1 % 14` and `23 ∣ 14! + 1`.
example : 23 ∈ PillaiPrimes :=
  (ErdosSwarm.Erdos1074.mem_pillaiPrimes_iff_bounded 23).2
    ⟨by norm_num, 14, by norm_num, by norm_num, by decide, by decide⟩

/-- info: 'ErdosSwarm.Results.erdos_1074_variants_PillaiPrimes_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_1074_variants_PillaiPrimes_init

/-- info: 'ErdosSwarm.Erdos1074.mem_pillaiPrimes_iff_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos1074.mem_pillaiPrimes_iff_of_lt

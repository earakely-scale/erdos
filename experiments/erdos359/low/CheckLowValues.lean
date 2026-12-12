import ErdosSwarm

/-! Check the initial values in Erdős problem 359 against the upstream statement and by index. -/

open Erdos359

example (A : ℕ → ℕ) (hA : IsGoodFor A 1) :
    A '' (Set.Iic 7) = {1, 2, 4, 5, 8, 10, 14, 15} :=
  ErdosSwarm.Results.erdos_359_variants_isGoodFor_1_low_values A hA

example (A : ℕ → ℕ) (hA : IsGoodFor A 1) : A 3 = 5 :=
  ErdosSwarm.Erdos359.lowValues_eq hA 3 (by decide)

example (A : ℕ → ℕ) (hA : IsGoodFor A 1) : A 7 = 15 :=
  ErdosSwarm.Erdos359.lowValues_eq hA 7 (by decide)

/-- info: 'ErdosSwarm.Erdos359.lowValues_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos359.lowValues_eq

/-- info: 'ErdosSwarm.Erdos359.isGoodFor_1_low_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos359.isGoodFor_1_low_values

/--
info: 'ErdosSwarm.Results.erdos_359_variants_isGoodFor_1_low_values' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_359_variants_isGoodFor_1_low_values

import ErdosSwarm

/-! Check the initial EHS segment against the upstream statement and its cutoff classification. -/

open Erdos1074 Nat
open ErdosSwarm.Erdos1074

example :
    nth EHSNumbers '' (Set.Icc 0 6) = {8, 9, 13, 14, 15, 16, 17} :=
  ErdosSwarm.Results.erdos_1074_variants_EHSNumbers_init

example : 12 ∉ EHSNumbers := fun h =>
  (by decide : 12 ∉ ({8, 9, 13, 14, 15, 16, 17} : Set ℕ))
    ((mem_ehsNumbers_iff_of_lt (by decide)).mp h)

example : 17 ∈ EHSNumbers := (mem_ehsNumbers_iff_of_lt (by decide)).mpr (by decide)

/-- info: 'ErdosSwarm.Erdos1074.mem_ehsNumbers_iff_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos1074.mem_ehsNumbers_iff_of_lt

/-- info: 'ErdosSwarm.Erdos1074.ehsNumbers_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos1074.ehsNumbers_init

/-- info: 'ErdosSwarm.Results.erdos_1074_variants_EHSNumbers_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_1074_variants_EHSNumbers_init

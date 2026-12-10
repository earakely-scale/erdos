import ErdosSwarm

/-! Checks for the ordinals in Erdős #1171 and the boundary case `j = 0`. -/

open Ordinal

universe u

example {j k : ℕ} (hjk : j ≤ k)
    (hk : OrdinalMultiColorRamsey.{u} (ω_ 1 ^ 2) (ω_ 1 * ω) 3 k) :
    OrdinalMultiColorRamsey.{u} (ω_ 1 ^ 2) (ω_ 1 * ω) 3 j :=
  ErdosSwarm.Erdos1171.mono_k hjk hk

example {α β : Ordinal.{u}} {k : ℕ} (hk : OrdinalMultiColorRamsey α β 3 k) :
    OrdinalMultiColorRamsey α β 3 0 :=
  ErdosSwarm.Erdos1171.mono_k (Nat.zero_le k) hk

/--
info: 'ErdosSwarm.Erdos1171.mono_k' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos1171.mono_k

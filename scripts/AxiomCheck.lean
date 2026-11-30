import Lean
import ErdosSwarm

/-! Fails unless every theorem under `ErdosSwarm` uses only Lean's three standard axioms. -/

open Lean Elab Command

elab "#check_swarm_axioms" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  let mut bad : Array (Name × Name) := #[]
  for (c, info) in env.constants.map₁.toList do
    if c.getRoot == `ErdosSwarm then
      if let .thmInfo _ := info then
        checked := checked + 1
        for a in ← liftCoreM (collectAxioms c) do
          unless allowed.contains a do bad := bad.push (c, a)
  if bad.isEmpty then
    logInfo m!"{checked} theorems use only propext, Classical.choice and Quot.sound"
  else
    throwError m!"not proved (disallowed axioms): {bad.toList}"

#check_swarm_axioms

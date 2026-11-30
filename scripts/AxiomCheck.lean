import Lean
import ErdosSwarm

/-!
Fails unless
* no constant under `ErdosSwarm` (theorem, definition, instance, auxiliary, ...) depends on `sorryAx`,
* no axiom is declared under `ErdosSwarm`, and
* every theorem under `ErdosSwarm` uses only Lean's three standard axioms
  (`propext`, `Classical.choice`, `Quot.sound`).
-/

open Lean Elab Command

elab "#check_swarm_axioms" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut theorems : Nat := 0
  let mut constants : Nat := 0
  let mut bad : Array (Name × Name) := #[]
  let mut sorried : Array Name := #[]
  let mut declaredAxioms : Array Name := #[]
  -- Both maps: imported constants and any declared in this file (so a scratch copy can demonstrate a failure).
  let all := env.constants.fold (fun acc c info => acc.push (c, info)) #[]
  for (c, info) in all do
    if c.getRoot == `ErdosSwarm then
      constants := constants + 1
      if let .axiomInfo _ := info then declaredAxioms := declaredAxioms.push c
      let axs ← liftCoreM (collectAxioms c)
      if axs.contains ``sorryAx then sorried := sorried.push c
      if let .thmInfo _ := info then
        theorems := theorems + 1
        for a in axs do
          unless allowed.contains a || a == ``sorryAx do bad := bad.push (c, a)
  let mut errors : Array MessageData := #[]
  unless sorried.isEmpty do
    errors := errors.push m!"uses sorry: {sorried.toList}"
  unless declaredAxioms.isEmpty do
    errors := errors.push m!"declares an axiom: {declaredAxioms.toList}"
  unless bad.isEmpty do
    errors := errors.push m!"not proved (disallowed axioms): {bad.toList}"
  if errors.isEmpty then
    logInfo m!"{theorems} theorems use only propext, Classical.choice and Quot.sound; \
      none of the {constants} constants under ErdosSwarm uses sorry"
  else
    throwError MessageData.joinSep errors.toList "\n"

#check_swarm_axioms

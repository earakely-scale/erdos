import Lean.CoreM
import Lean.Replay
import Lean.Util.CollectAxioms
import Lean.Util.Path

/-! Check the compiled proof against the pinned FC environment in a fresh Lean process. -/

open Lean

private def checkTargets (fc : ConstantInfo) : CoreM Unit := do
  let kernel := (← getEnv).toKernelEnv
  let some target := kernel.find? `Bounty.replayTarget
    | throwError "missing Bounty.replayTarget in the checked module"
  let levels := fc.levelParams.map Level.param
  unless target.levelParams.length == levels.length &&
      target.instantiateTypeLevelParams levels == fc.type do
    throwError "Bounty.replayTarget has a different type from Erdos944.erdos_944"
  let expected := #[``propext, ``Classical.choice, ``Quot.sound].qsort Name.lt
  for name in [`Bounty.Erdos944Proof.erdos944_four, `Bounty.Erdos944Proof.erdos944_five,
      `Bounty.Erdos944Proof.erdos944_ge_six, `Bounty.Erdos944Proof.erdos944_all,
      `Bounty.target, `Bounty.replayTarget] do
    let some (.thmInfo _) := kernel.find? name | throwError "missing theorem {name}"
    let axioms ← collectAxioms name
    IO.println s!"'{name}' depends on axioms: {axioms.toList}"
    unless axioms == expected do
      throwError "unexpected axiom dependencies for {name}: {axioms.toList}"

def main (args : List String) : IO Unit := do
  let [path] := args | throw <| IO.userError "expected the path to Replay.olean"
  initSearchPath (← findSysroot)
  let base ← importModules #[{ module := `FormalConjectures.ErdosProblems.«944» }] {}
  let some fc := base.find? `Erdos944.erdos_944
    | throw <| IO.userError "missing pinned FC theorem Erdos944.erdos_944"
  let (data, _) ← readModuleData path
  -- Replay.lean uses ordinary imports, so its single .olean contains the proof bodies.
  let constants : Std.HashMap Name ConstantInfo := data.constants.foldl (init := ∅)
    fun acc info => acc.insert info.name info
  let checked ← base.replay constants
  (checkTargets fc).toIO' { fileName := path, fileMap := default } { env := checked }

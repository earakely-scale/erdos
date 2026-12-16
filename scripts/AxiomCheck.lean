import Lean
import ErdosSwarm

/-!
Fails unless every constant declared in an `ErdosSwarm` module, whatever its name (theorem, definition, instance,
auxiliary, `private`, or declared outside the `ErdosSwarm` namespace with `_root_`),
* doesn't depend on `sorryAx`,
* isn't an axiom, and
* uses only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

Constants are taken by the module that declares them, not by name: `theorem _root_.x` in `ErdosSwarm/Results.lean` is
named `x` and a `private` one `_private.…`, and both are the swarm's. A constant declared in this file has no module and
counts too, so a scratch copy can demonstrate a failure (`scripts/check.sh --changed` puts the theorems a change adds to
`Results.lean` here).

It also lists, without failing, the swarm's constants that run code the kernel never checks: those marked
`implemented_by`, `extern` or `[init]` (an `initialize` block), and those declared `unsafe` or `partial`.
-/

open Lean Elab Command

namespace AxiomCheck

/-- For each module index, whether it is an `ErdosSwarm` module. Read once: `header.moduleNames` builds a new array on
every call, so calling it per constant took minutes on head. -/
def swarmModules (env : Environment) : Array Bool :=
  env.header.moduleNames.map (·.getRoot == `ErdosSwarm)

/-- The swarm's constants: declared in an `ErdosSwarm` module, or in this file (no module index) but not by this
check. -/
def isSwarm (env : Environment) (mods : Array Bool) (c : Name) : Bool :=
  match env.getModuleIdxFor? c with
  | some i => mods[i.toNat]?.getD false
  | none => !(`AxiomCheck).isPrefixOf c

/-- Whether `c`'s code is outside what the kernel checks. -/
def runsUncheckedCode (env : Environment) (c : Name) (info : ConstantInfo) : Bool :=
  info.isUnsafe || info.isPartial || (Compiler.getImplementedBy? env c).isSome || isExtern env c ||
    isIOUnitInitFn env c || (getInitFnNameFor? env c).isSome

elab "#check_swarm_axioms" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  -- Both maps: imported constants and any declared in this file.
  let mods := swarmModules env
  let swarm := env.constants.fold (init := #[]) fun acc c info => if isSwarm env mods c then acc.push (c, info) else acc
  let theorems := (swarm.filter fun (_, info) => info matches .thmInfo _).size
  let declaredAxioms := swarm.filterMap fun (c, info) => if info matches .axiomInfo _ then some c else none
  let unchecked := swarm.filterMap fun (c, info) => if runsUncheckedCode env c info then some c else none
  let mut errors : Array MessageData := #[]
  unless declaredAxioms.isEmpty do
    errors := errors.push m!"declares an axiom: {declaredAxioms.toList}"
  let mut sorried : Array Name := #[]
  let mut bad : Array (Name × Name) := #[]
  for (c, _) in swarm do
    for a in ← liftCoreM (collectAxioms c) do
      if a == ``sorryAx then sorried := sorried.push c
      else unless allowed.contains a do bad := bad.push (c, a)
  unless sorried.isEmpty do
    errors := errors.push m!"uses sorry: {sorried.toList}"
  unless bad.isEmpty do
    errors := errors.push m!"not proved (disallowed axioms): {bad.toList}"
  unless unchecked.isEmpty do
    logWarning m!"run code the kernel doesn't check (implemented_by, extern, initialize, unsafe or partial): \
      {unchecked.toList}"
  if errors.isEmpty then
    logInfo m!"{theorems} theorems use only propext, Classical.choice and Quot.sound; \
      none of the {swarm.size} constants declared in ErdosSwarm modules uses sorry"
  else
    throwError MessageData.joinSep errors.toList "\n"

end AxiomCheck

#check_swarm_axioms

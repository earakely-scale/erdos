import Lean

/-!
Fails unless every `type_of% @X` in `ErdosSwarm/Results.lean` takes the type of an upstream constant.

Inside `namespace ErdosSwarm.Results`, Lean resolves a bare `X` to `ErdosSwarm.Results.X` or `ErdosSwarm.X` when one
of those exists. `type_of%` then takes the type of the swarm's own lemma, not the Formal Conjectures statement, and the
result can drift from upstream without any check noticing. When a swarm constant shares the upstream name, write
`type_of% @_root_.X` (or rename the swarm lemma).

The check does not guess how names resolve. It elaborates `ErdosSwarm/Results.lean` with Lean's own frontend, so
`namespace`, `open`, `open … in`, `export`, comments, strings and character literals all behave exactly as in the
build, and then reads off the info trees which constant each `type_of% @X` actually elaborated to. Every `type_of%` in
the parsed commands (docstrings are not commands, so their examples are skipped) must be applied to `@ident`, and that
identifier must elaborate to exactly one constant that is neither named under `ErdosSwarm` nor declared in an
`ErdosSwarm` module (or in `Results.lean` itself).

Run from the repository root: `lake env lean --run scripts/TypeOfCheck.lean`. (`--run`, not `#eval`: importing the
header registers new environment extensions, which the enclosing elaborator of an `#eval` must not see.)
-/

open Lean Elab

namespace TypeOfCheck

/-- Every `type_of% t` node in `stx`, outermost first. -/
partial def typeOfNodes (stx : Syntax) : Array Syntax :=
  let here := if stx.getKind == ``Lean.Parser.Term.typeOf then #[stx] else #[]
  stx.getArgs.foldl (fun acc a => acc ++ typeOfNodes a) here

/-- `(start, stop, constant)` for every term in the info trees that elaborated to a bare constant. -/
def constTerms (trees : PersistentArray InfoTree) : Array (String.Pos.Raw × String.Pos.Raw × Name) :=
  trees.foldl (init := #[]) fun acc t =>
    t.foldInfo (init := acc) fun _ info acc =>
      match info with
      | .ofTermInfo ti =>
        match ti.expr, ti.stx.getPos?, ti.stx.getTailPos? with
        | .const n _, some a, some b => acc.push (a, b, n)
        | _, _, _ => acc
      | _ => acc

/-- Whether constant `n` belongs to the swarm: named under `ErdosSwarm`, declared in an `ErdosSwarm` module, or
declared in the file being checked (which has no module index). -/
def isSwarm (env : Environment) (n : Name) : Bool :=
  n.getRoot == `ErdosSwarm ||
    match env.getModuleIdxFor? n with
    | some i => (env.header.moduleNames[i.toNat]?.map (·.getRoot == `ErdosSwarm)).getD true
    | none => true

/-- Importing the header runs the imported modules' initializers, which must be enabled first. -/
unsafe def run (file : System.FilePath) (mainModule : Name) : IO Unit := do
  enableInitializersExecution
  let src ← IO.FS.readFile file
  let inputCtx := Parser.mkInputContext src file.toString
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let (env, messages) ← processHeader header {} messages inputCtx (trustLevel := 1024) (mainModule := mainModule)
  let opts := Elab.async.set {} false
  let s ← IO.processCommands inputCtx parserState (Command.mkState env messages opts)
  let env := s.commandState.env
  let msgs := s.commandState.messages
  let fail := fun (lines : List String) =>
    throw <| IO.userError ("\n".intercalate (s!"{file}: type_of% check failed:" :: lines))
  if msgs.hasErrors then
    let errs ← (msgs.toList.filter (·.severity == .error)).mapM (·.toString)
    fail errs
  let consts := constTerms s.commandState.infoState.trees
  let nodes := s.commands.flatMap typeOfNodes
  let mut errors : Array String := #[]
  for node in nodes do
    let pos := node.getPos?.getD 0
    let line := (inputCtx.fileMap.toPosition pos).line
    let arg := node[1]
    let written := arg.reprint.getD (toString arg) |>.trimAscii.toString
    unless arg.getKind == ``Lean.Parser.Term.explicit && arg[1].isIdent do
      errors := errors.push s!"{file}:{line}: `type_of% {written}` is not of the form `type_of% @name`"
      continue
    let some a := arg.getPos? | errors := errors.push s!"{file}:{line}: `type_of% {written}` has no position"; continue
    let some b := arg.getTailPos? | errors := errors.push s!"{file}:{line}: `type_of% {written}` has no position"; continue
    let resolved := (consts.filter fun (a', b', _) => a ≤ a' && b' ≤ b).map (·.2.2) |>.toList.eraseDups
    match resolved with
    | [] => errors := errors.push s!"{file}:{line}: `type_of% {written}` did not elaborate to a constant"
    | [n] =>
      if isSwarm env n then
        errors := errors.push
          s!"{file}:{line}: `type_of% {written}` resolves to the swarm constant `{n}`, not an upstream statement"
    | ns => errors := errors.push s!"{file}:{line}: `type_of% {written}` elaborates to several constants {ns}"
  if nodes.isEmpty then
    errors := errors.push s!"{file}: no `type_of%` found"
  unless errors.isEmpty do
    fail errors.toList
  IO.println s!"all {nodes.size} type_of% names in {file} resolve to upstream constants"

end TypeOfCheck

/-- With no argument, checks `ErdosSwarm/Results.lean`. `scripts/check.sh --changed` passes a scratch file holding only
the theorems a change adds to it, elaborated in the same namespace. -/
unsafe def main (args : List String) : IO Unit :=
  TypeOfCheck.run (args.headD "ErdosSwarm/Results.lean") `ErdosSwarm.Results

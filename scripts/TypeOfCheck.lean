import Lean

/-!
Fails unless `ErdosSwarm/Results.lean` states each result as an upstream statement, and declares nothing else:

* After its imports, the file is its module docstring, `namespace ErdosSwarm.Results`, then only `theorem` (or `lemma`)
  declarations, then `end ErdosSwarm.Results`. A declaration may carry a docstring but no other modifier (no attribute,
  `private`, `protected`, `noncomputable`, `unsafe` or `partial`), and its name may not start with `_root_`. Any other
  command (`example`, `def`, `axiom`, `#eval`, `run_cmd`, `set_option`, `open`, another `namespace`, `… in`, …) is
  refused: it could declare a result outside `ErdosSwarm.Results`, run code, or change how the file is checked.
* Every constant the file declares is named under `ErdosSwarm.Results`.
* Each theorem's statement is one `type_of% @X`, or `¬ (type_of% @X)`, and its type in the environment is `X`'s type
  (or its negation), so a notation or macro can't make the statement something else.
* The problem number in each theorem's name (its first `erdos_<n>`) is the one `X` lives under (`Erdos<n>`), so a
  result named for one problem can't state another's.
* Every `type_of% @X` takes the type of an upstream constant:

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

open Lean Elab Meta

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

/-- The digits after the first `erdos_` in `s`. -/
def numberInName (s : String) : Option String :=
  match s.splitOn "erdos_" with
  | _ :: after :: _ =>
    let ds := after.toList.takeWhile Char.isDigit
    if ds.isEmpty then none else some (String.ofList ds)
  | _ => none

/-- `n` for a constant under the namespace `Erdos<n>`. -/
def numberOfStatement (x : Name) : Option String :=
  let s := x.getRoot.toString.toList
  let ds := s.drop 5
  if "Erdos".toList.isPrefixOf s && !ds.isEmpty && ds.all Char.isDigit then some (String.ofList ds) else none

/-- The namespace every result is declared in. -/
def resultsNs : Name := `ErdosSwarm.Results

/-- For a `theorem` or `lemma` command with no modifier but a docstring, its declared name (relative to the current
namespace) and its signature; `none` for any other command. -/
def bareTheorem? (cmd : Syntax) : Option (Syntax × Syntax) :=
  -- `lemma` is Mathlib's macro for `theorem`, with the same shape: modifiers, then `lemma declId declSig declVal`.
  let decl? := if cmd.getKind == ``Lean.Parser.Command.declaration && cmd[1].getKind == ``Lean.Parser.Command.theorem
    then some cmd[1] else if cmd.getKind == `lemma then some cmd[1] else none
  decl?.bind fun decl =>
    if cmd[0].getArgs.toList.drop 1 |>.all (·.isNone) then some (decl[1][0], decl[2]) else none

/-- The type of `x`, or its negation, is `t` (up to universe levels and reducible unfolding). -/
def statesUpstream (t : Expr) (x : ConstantInfo) : MetaM Bool := do
  let xt ← x.levelParams.mapM fun _ => mkFreshLevelMVar
  let xn ← x.levelParams.mapM fun _ => mkFreshLevelMVar
  withReducible do
    isDefEq t (x.instantiateTypeLevelParams xt) <||> isDefEq t (mkNot (x.instantiateTypeLevelParams xn))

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
  let lineOf := fun (stx : Syntax) => (inputCtx.fileMap.toPosition (stx.getPos?.getD 0)).line
  let mut errors : Array String := #[]
  -- The file's shape: module docstrings, `namespace ErdosSwarm.Results`, bare theorems, `end ErdosSwarm.Results`.
  let mut phase := 0  -- 0 before the namespace, 1 inside it, 2 after it
  let mut theorems : Array (Syntax × Name × Syntax) := #[]  -- (command, declared name, signature)
  for cmd in s.commands do
    let k := cmd.getKind
    if k == ``Lean.Parser.Command.moduleDoc || k == ``Lean.Parser.Command.eoi then continue
    if phase == 0 && k == ``Lean.Parser.Command.namespace && cmd[1].getId == resultsNs then
      phase := 1
    else if phase == 1 && k == ``Lean.Parser.Command.end && cmd[1][0].getId == resultsNs then
      phase := 2
    else if let (1, some (id, sig)) := (phase, bareTheorem? cmd) then
      if id.getId.getRoot == `_root_ then
        errors := errors.push s!"{file}:{lineOf cmd}: `{id.getId}` is declared outside `{resultsNs}`"
      else
        theorems := theorems.push (cmd, resultsNs ++ id.getId, sig)
    else
      let shown := ((cmd.reprint.getD "").trimAscii.toString.splitOn "\n").headD ""
      errors := errors.push s!"{file}:{lineOf cmd}: only bare theorems inside `namespace {resultsNs}` are allowed, \
        not `{shown}`"
  unless phase == 2 do
    errors := errors.push s!"{file}: the results must sit between `namespace {resultsNs}` and `end {resultsNs}`"
  -- Whatever the commands look like, everything the file declares must be under `ErdosSwarm.Results`.
  for (n, _) in env.constants.map₂.toList do
    unless resultsNs.isPrefixOf n do
      errors := errors.push s!"{file}: declares `{n}`, outside `{resultsNs}`"
  let consts := constTerms s.commandState.infoState.trees
  let nodes := s.commands.flatMap typeOfNodes
  let mut upstream : Array (String.Pos.Raw × Name) := #[]  -- each well-formed `type_of% @X`, by position, and `X`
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
      else
        upstream := upstream.push (pos, n)
    | ns => errors := errors.push s!"{file}:{line}: `type_of% {written}` elaborates to several constants {ns}"
  if nodes.isEmpty then
    errors := errors.push s!"{file}: no `type_of%` found"
  -- Each theorem's type in the environment is its one `type_of% @X` (or its negation).
  let coreCtx : Core.Context := { fileName := file.toString, fileMap := inputCtx.fileMap, maxHeartbeats := 0 }
  for (cmd, name, sig) in theorems do
    let line := lineOf cmd
    match (typeOfNodes sig).toList with
    | [node] =>
      let some (_, x) := upstream.find? (·.1 == node.getPos?.getD 0) | continue  -- already reported above
      let some (.thmInfo t) := env.find? name
        | errors := errors.push s!"{file}:{line}: `{name}` is not a theorem in the environment"; continue
      let some xi := env.find? x | continue
      let (ok, _, _) ← (statesUpstream t.type xi).toIO coreCtx { env }
      unless ok do
        errors := errors.push s!"{file}:{line}: `{name}`'s type is not `{x}`'s statement or its negation"
      match numberInName (name.replacePrefix resultsNs .anonymous).toString, numberOfStatement x with
      | some a, some b =>
        unless a == b do
          errors := errors.push s!"{file}:{line}: `{name}` names Erdős #{a} but states `{x}`, a statement of Erdős #{b}"
      | none, _ => errors := errors.push s!"{file}:{line}: `{name}` names no problem (`erdos_<n>`)"
      | _, none => errors := errors.push s!"{file}:{line}: `{x}` isn't under a problem's namespace (`Erdos<n>`)"
    | _ =>
      errors := errors.push
        s!"{file}:{line}: `{name}` must state exactly one `type_of% @<upstream name>` (or its negation)"
  unless errors.isEmpty do
    fail errors.toList
  IO.println s!"all {nodes.size} type_of% names in {file} resolve to upstream constants, and its {theorems.size} \
    theorems state them"

end TypeOfCheck

/-- With no argument, checks `ErdosSwarm/Results.lean`. `scripts/check.sh --changed` passes a scratch file holding only
the theorems a change adds to it, elaborated in the same namespace. -/
unsafe def main (args : List String) : IO Unit :=
  TypeOfCheck.run (args.headD "ErdosSwarm/Results.lean") `ErdosSwarm.Results

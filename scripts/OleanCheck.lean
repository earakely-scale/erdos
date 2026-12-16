import Lean

/-!
Checks the build's `.olean` files in a process where no swarm code runs, and fails unless

* every constant declared in an `ErdosSwarm` module, whatever its name (`_root_`, `private` and auxiliary ones
  included), doesn't depend on `sorryAx`, isn't an axiom, uses only Lean's three standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`), and isn't an initializer (`[init]`, `[builtin_init]`, however it was attached);
* no such constant that a swarm theorem depends on (through its type or value, transitively) is `implemented_by` or
  `extern`. Elsewhere they may be: an elaborator's code (an `elab_rules` that uses `unsafe`, as the LRAT readers'
  do) runs only while the build elaborates, the kernel never runs compiled code, and a proof can lean on it only
  through `Lean.ofReduceBool` or `Lean.trustCompiler`, which the axiom rule refuses;
* every constant `ErdosSwarm/Results.lean` declares is named under `ErdosSwarm.Results` and is one of its result lines
  outside comments, `theorem NAME : type_of% @X` (or `: ¬ (type_of% @X)`), or an auxiliary (internal) constant;
* each such `X`, resolved as Lean resolves it inside `namespace ErdosSwarm.Results` with nothing open, is an upstream
  constant (not named under `ErdosSwarm`, not declared in an `ErdosSwarm` module), and the theorem's type is exactly
  `X`'s, or its negation, with `X`'s universe parameters renamed one to one;
* the problem number in each result's name (its first `erdos_<n>`) is the one `X` lives under (`Erdos<n>`).

Run from the repository root: `lake env lean --run scripts/OleanCheck.lean`. This file imports only `Lean`. The build
is imported when `main` runs, with `importModules (loadExts := false)`: no environment extension is set up from the
imported data, so no `[init]` declaration of an imported module runs (Lean runs them only while loading extensions, and
only once `enableInitializersExecution` has been called, which the import of this file's header switched off again),
and nothing is elaborated, so no swarm elaborator or macro runs either. The axioms are found by walking the
declarations themselves, since the axiom lists modules store aren't loaded. `scripts/TypeOfCheck.lean` elaborates
`Results.lean` and so does run swarm code: its messages are exact, but a change can stop it early with exit code 0, so
this check doesn't rely on it, and `scripts/check.sh` runs it after this check and the kernel replay. The build's swarm
code, which runs before this check, may still have rewritten files it reads, this one included; only a build that can
write nothing else closes that.
-/

open Lean

namespace OleanCheck

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def resultsNs : Name := `ErdosSwarm.Results

/-- One result line of `Results.lean`. -/
structure Result where
  line : Nat
  /-- As written, relative to `ErdosSwarm.Results`. -/
  name : Name
  /-- The `X` of `type_of% @X`, as written. -/
  written : String
  negated : Bool

def skipWs (cs : List Char) : List Char := cs.dropWhile Char.isWhitespace

/-- `s` with its comments (`--` to the end of the line, and nested `/- … -/`, docstrings included) blanked out, line
breaks kept, so the examples in a docstring aren't read as results. -/
def blankComments (s : String) : String := Id.run do
  let cs := s.toList.toArray
  let mut out : Array Char := #[]
  let mut depth := 0
  let mut i := 0
  while i < cs.size do
    let c := cs[i]!
    let n := cs[i + 1]?.getD ' '
    if c == '/' && n == '-' then
      depth := depth + 1
      out := (out.push ' ').push ' '
      i := i + 2
    else if depth > 0 && c == '-' && n == '/' then
      depth := depth - 1
      out := (out.push ' ').push ' '
      i := i + 2
    else if depth == 0 && c == '-' && n == '-' then
      while i < cs.size && cs[i]! != '\n' do
        out := out.push ' '
        i := i + 1
    else
      out := out.push (if depth > 0 && c != '\n' then ' ' else c)
      i := i + 1
  return String.ofList out.toList

/-- `none` for a line that isn't a `theorem` or `lemma` line; the result, or why the line isn't one, for one that is.
`scripts/check.sh` already refuses a result line without `: type_of% @` or `: ¬ (type_of% @`, so a result is one
line. -/
def parseLine (lineNo : Nat) (raw : String) : Option (Except String Result) := Id.run do
  let cs := skipWs raw.toList
  let kw? := ["theorem", "lemma"].find? fun kw =>
    kw.toList.isPrefixOf cs && ((cs.drop kw.length).head?.map Char.isWhitespace).getD false
  let some kw := kw? | return none
  let bad := some <| .error
    s!"line {lineNo}: not `theorem <name> : type_of% @<upstream>` (or `: ¬ (type_of% @<upstream>)`)"
  let rest := skipWs (cs.drop kw.length)
  let nameCs := rest.takeWhile (!·.isWhitespace)
  let rest := skipWs (rest.drop nameCs.length)
  unless rest.head? == some ':' do return bad
  let rest := skipWs rest.tail
  let neg := "¬ (type_of% @".toList
  let pos := "type_of% @".toList
  let (negated, rest) :=
    if neg.isPrefixOf rest then (true, rest.drop neg.length)
    else if pos.isPrefixOf rest then (false, rest.drop pos.length)
    else (false, [])
  let x := rest.takeWhile fun c => !c.isWhitespace && c != ')'
  if x.isEmpty || nameCs.isEmpty then return bad
  if negated && (rest.drop x.length).head? != some ')' then return bad
  return some (.ok { line := lineNo, name := (String.ofList nameCs).toName, written := String.ofList x, negated })

/-- `X` as Lean resolves it inside `namespace ErdosSwarm.Results` with nothing open: `ErdosSwarm.Results.X` or
`ErdosSwarm.X` when one exists (the swarm's own, refused), else `X`; `_root_.X` is `X`. -/
def resolve (env : Environment) (written : String) : Except String Name :=
  let x := written.toName
  if x.getRoot == `_root_ then
    let x := x.replacePrefix `_root_ .anonymous
    if env.contains x then .ok x else .error s!"`{written}` names no constant"
  else
    let shadows := [resultsNs ++ x, `ErdosSwarm ++ x].filter env.contains
    if !shadows.isEmpty then
      .error s!"`{written}` resolves to the swarm's {shadows}, not to an upstream statement"
    else if env.contains x then .ok x
    else .error s!"`{written}` names no constant"

/-- The digits after the first `erdos_` in `s`. -/
def numberInName (s : String) : Option String :=
  match s.splitOn "erdos_" with
  | _ :: after :: _ =>
    let ds := after.toList.takeWhile Char.isDigit
    if ds.isEmpty then none else some (String.ofList ds)
  | _ => none

/-- `n` for a constant under the namespace `Erdos<n>`. -/
def numberOfStatement (x : Name) : Option String :=
  let s := x.getRoot.toString
  let ds := (s.toList.drop 5)
  if "Erdos".toList.isPrefixOf s.toList && !ds.isEmpty && ds.all Char.isDigit then some (String.ofList ds) else none

abbrev Renaming := StateT (Std.HashMap Name Name) Option

/-- `l` is `p` with `p`'s universe parameters renamed (one to one, consistently). -/
partial def matchLevel (p l : Level) : Renaming Unit := do
  match p, l with
  | .param a, .param b =>
    match (← get)[a]? with
    | some b' => guard (b' == b)
    | none =>
      guard (!((← get).values.contains b))
      modify (·.insert a b)
  | .zero, .zero => pure ()
  | .succ p, .succ l => matchLevel p l
  | .max p q, .max l m => do matchLevel p l; matchLevel q m
  | .imax p q, .imax l m => do matchLevel p l; matchLevel q m
  | _, _ => failure

/-- `e` is `p` with `p`'s universe parameters renamed; binder names and binder info aside. -/
partial def matchExpr (p e : Expr) : Renaming Unit := do
  match p.consumeMData, e.consumeMData with
  | .bvar i, .bvar j => guard (i == j)
  | .sort p, .sort l => matchLevel p l
  | .const n ps, .const m ls =>
    guard (n == m && ps.length == ls.length)
    for (p, l) in ps.zip ls do matchLevel p l
  | .app f a, .app g b => do matchExpr f g; matchExpr a b
  | .lam _ t b _, .lam _ u c _ => do matchExpr t u; matchExpr b c
  | .forallE _ t b _, .forallE _ u c _ => do matchExpr t u; matchExpr b c
  | .letE _ t v b _, .letE _ u w c _ => do matchExpr t u; matchExpr v w; matchExpr b c
  | .lit a, .lit b => guard (a == b)
  | .proj s i a, .proj t j b => do guard (s == t && i == j); matchExpr a b
  | _, _ => failure

/-- The theorem's type is `x`'s type, or its negation, up to renaming `x`'s universe parameters. -/
def states (thm x : ConstantInfo) (negated : Bool) : Bool :=
  let target? := if negated then
      match thm.type.consumeMData with
      | .app (.const ``Not []) t => some t
      | _ => none
    else some thm.type
  match target? with
  | some t => (matchExpr x.type t |>.run {}).isSome
  | none => false

/-- The constants the kernel meets checking `c`: those in its type and value, and an inductive's constructors. -/
def deps (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.axiomInfo v) => v.type.getUsedConstants
  | some (.defnInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.thmInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.opaqueInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.ctorInfo v) => v.type.getUsedConstants
  | some (.recInfo v) => v.type.getUsedConstants
  | some (.inductInfo v) => v.type.getUsedConstants ++ v.ctors.toArray
  | _ => #[]

/-- The axioms each constant reachable from `roots` depends on, from one walk over all of them. Lean's `collectAxioms`
starts afresh for each constant, and without the axiom lists modules export (which this process doesn't load) walks
the whole library each time. Iterative, so a long chain of dependencies can't overflow the stack. As in
`collectAxioms`, a constant met again while its own walk is open (an inductive from its constructors) adds nothing
there; it is counted where its walk closes. -/
def axiomsFrom (env : Environment) (roots : Array Name) : Std.HashMap Name NameSet := Id.run do
  let mut memo : Std.HashMap Name NameSet := {}
  for r in roots do
    if memo.contains r then continue
    memo := memo.insert r {}
    let mut stack : Array (Name × Array Name × Nat) := #[(r, deps env r, 0)]
    while h : 0 < stack.size do
      let (c, ds, i) := stack[stack.size - 1]
      if h' : i < ds.size then
        stack := stack.set (stack.size - 1) (c, ds, i + 1)
        let d := ds[i]
        unless memo.contains d do
          memo := memo.insert d {}
          stack := stack.push (d, deps env d, 0)
      else
        stack := stack.pop
        let mut s : NameSet := if env.find? c matches some (.axiomInfo _) then NameSet.empty.insert c else {}
        for d in ds do
          if let some t := memo[d]? then s := t.foldl (init := s) fun acc a => acc.insert a
        memo := memo.insert c s
  return memo

/-- Whether `c` runs at import: an initializer, however the attribute got there. -/
def runsAtImport (env : Environment) (c : Name) : Bool :=
  hasInitAttr env c || isIOUnitInitFn env c

/-- Whether `c`'s compiled code is something other than its definition. -/
def compiledElsewhere (env : Environment) (c : Name) : Bool :=
  (Compiler.getImplementedBy? env c).isSome || isExtern env c

/-- The swarm constants the kernel meets checking any of `roots`, walked iteratively with `deps`. Only swarm constants
are followed, since nothing upstream can refer to one. -/
def reachedFrom (env : Environment) (isSwarm : Name → Bool) (roots : Array Name) : Std.HashSet Name := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut stack := roots
  while h : 0 < stack.size do
    let c := stack[stack.size - 1]
    stack := stack.pop
    if seen.contains c then continue
    seen := seen.insert c
    for d in deps env c do
      if isSwarm d && !seen.contains d then stack := stack.push d
  return seen

def check (env : Environment) (results : String) : IO (Array String × String) := do
  let mods := env.header.moduleNames
  let swarmMod := mods.map (·.getRoot == `ErdosSwarm)
  let some resultsIdx := mods.findIdx? (· == resultsNs)
    | return (#["the build has no module ErdosSwarm.Results"], "")
  let modOf := fun (c : Name) => (env.getModuleIdxFor? c).map (·.toNat)
  let isSwarm := fun (c : Name) => c.getRoot == `ErdosSwarm || ((modOf c).map (swarmMod[·]?.getD true)).getD true
  let mut swarm : Array (Name × ConstantInfo) := #[]
  for (c, info) in env.constants.map₁.toList do
    if let some i := modOf c then
      if swarmMod[i]?.getD false then swarm := swarm.push (c, info)
  let mut errors : Array String := #[]
  -- Axioms, sorry, initializers, and compiled code a theorem depends on, by module.
  let axioms := axiomsFrom env (swarm.map (·.1))
  let swarmSet : Std.HashSet Name := swarm.foldl (init := {}) fun s (c, _) => s.insert c
  let reached := reachedFrom env (swarmSet.contains ·)
    (swarm.filterMap fun (c, info) => if info matches .thmInfo _ then some c else none)
  let mut theorems := 0
  for (c, info) in swarm do
    if info matches .thmInfo _ then theorems := theorems + 1
    if info matches .axiomInfo _ then errors := errors.push s!"declares an axiom: {c}"
    if runsAtImport env c then errors := errors.push s!"runs code at import (an initializer): {c}"
    if compiledElsewhere env c && reached.contains c then
      errors := errors.push
        s!"a theorem depends on {c}, whose compiled code isn't its definition (implemented_by or extern)"
    for a in (axioms[c]?.getD {}).toList do
      if a == ``sorryAx then errors := errors.push s!"uses sorry: {c}"
      else unless allowed.contains a do errors := errors.push s!"not proved, uses the axiom {a}: {c}"
  -- The results: each line of Results.lean against what the module declares.
  let mut lines : Array Result := #[]
  let mut n := 0
  for raw in (blankComments results).splitOn "\n" do
    n := n + 1
    match parseLine n raw with
    | none => pure ()
    | some (.ok r) => lines := lines.push r
    | some (.error e) => errors := errors.push s!"ErdosSwarm/Results.lean: {e}"
  let declared := lines.map (resultsNs ++ ·.name)
  for (c, _) in swarm do
    if modOf c == some resultsIdx then
      if !resultsNs.isPrefixOf c then
        errors := errors.push s!"ErdosSwarm/Results.lean declares {c}, outside {resultsNs}"
      else if !c.isInternal && !declared.contains c then
        errors := errors.push s!"ErdosSwarm/Results.lean declares {c}, which isn't one of its result lines"
  for r in lines do
    let at_ := s!"ErdosSwarm/Results.lean:{r.line}"
    let full := resultsNs ++ r.name
    let some thm := env.find? full | errors := errors.push s!"{at_}: {full} isn't in the build"; continue
    unless modOf full == some resultsIdx && (thm matches .thmInfo _) do
      errors := errors.push s!"{at_}: {full} isn't a theorem declared in ErdosSwarm/Results.lean"
      continue
    match resolve env r.written with
    | .error e => errors := errors.push s!"{at_}: {e}"
    | .ok x =>
      let some xi := env.find? x | continue
      if isSwarm x then
        errors := errors.push s!"{at_}: `{r.written}` is the swarm's {x}, not an upstream statement"
      else if !states thm xi r.negated then
        let what := if r.negated then s!"the negation of {x}'s statement" else s!"{x}'s statement"
        errors := errors.push s!"{at_}: {full}'s type is not {what}"
      match numberInName r.name.toString, numberOfStatement x with
      | some a, some b =>
        unless a == b do
          errors := errors.push s!"{at_}: {r.name} names Erdős #{a} but states {x}, under Erdős #{b}"
      | none, _ => errors := errors.push s!"{at_}: {r.name} names no problem (`erdos_<n>`)"
      | _, none => errors := errors.push s!"{at_}: {x} isn't under a problem's namespace (`Erdos<n>`)"
  return (errors, s!"{swarm.size} constants declared in {(swarmMod.filter id).size} ErdosSwarm modules \
    ({theorems} theorems) use only propext, Classical.choice and Quot.sound, none is an initializer, and no theorem \
    depends on implemented_by or extern code; \
    the {lines.size} results in ErdosSwarm/Results.lean state the upstream statements their names give")

end OleanCheck

def main (_ : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  if ← isInitializerExecutionEnabled then
    throw <| IO.userError "initializers are enabled in this process: run `lake env lean --run scripts/OleanCheck.lean`"
  let env ← importModules #[{ module := `ErdosSwarm }] {} (loadExts := false)
  let (errors, summary) ← OleanCheck.check env (← IO.FS.readFile "ErdosSwarm/Results.lean")
  if errors.isEmpty then
    IO.println s!"OleanCheck: {summary}"
    return 0
  IO.eprintln s!"OleanCheck failed ({errors.size}):"
  for e in errors do IO.eprintln s!"  {e}"
  return 1

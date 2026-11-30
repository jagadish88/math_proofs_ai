import TreeLowerBound

/-!
# Statement exporter

Run with `lake env lean checker/ExportStatement.lean` after `lake build`.

Prints a JSON object to stdout describing:
* the main theorem: its pretty-printed type, docstring and source range;
* the axioms it depends on;
* every project-local definition (not theorem) that the *statement* depends on, transitively
  through types and definition bodies, in dependency order, with source ranges and docstrings.

Proofs are not followed: by proof irrelevance they cannot change the meaning of the statement.
Constants from Mathlib / core Lean are treated as trusted and are not expanded.
-/

open Lean Meta Elab Command

namespace StatementExport

def rootName : Name := `TreeLowerBound.lowerBound_proved

def projectPrefix : Name := `TreeLowerBound

def isProjectModule (env : Environment) (c : Name) : Bool :=
  match env.getModuleIdxFor? c with
  | some idx => projectPrefix.isPrefixOf (env.header.moduleNames[idx.toNat]!)
  | none => false

def moduleOf (env : Environment) (c : Name) : Option Name :=
  (env.getModuleIdxFor? c).map fun idx => env.header.moduleNames[idx.toNat]!

/-- Constants mentioned in the "meaning" of `c`: its type, and for non-theorems its body
(and constructors for inductives). -/
def meaningDeps (env : Environment) (c : Name) : Array Name := Id.run do
  let some info := env.find? c | return #[]
  let mut out := info.type.getUsedConstants
  match info with
  | .defnInfo d => out := out ++ d.value.getUsedConstants
  | .opaqueInfo d => out := out ++ d.value.getUsedConstants
  | .inductInfo d => out := out ++ d.ctors.toArray
  | .ctorInfo d => out := out.push d.induct
  | _ => pure ()
  return out

/-- DFS post-order over project-local, non-theorem constants reachable from the statement. -/
partial def visit (env : Environment) (c : Name) :
    StateM (NameSet × Array Name) Unit := do
  let (seen, _) ← get
  if seen.contains c then return
  modify fun (s, o) => (s.insert c, o)
  for d in meaningDeps env c do
    if isProjectModule env d then
      match env.find? d with
      | some (.thmInfo _) => pure ()   -- proofs are irrelevant to the meaning
      | some _ => visit env d
      | none => pure ()
  modify fun (s, o) => (s, o.push c)

def posJson (p : Position) : Json := Json.mkObj [("line", p.line), ("column", p.column)]

def declJson (c : Name) : MetaM (Option Json) := do
  let env ← getEnv
  let some ranges ← findDeclarationRanges? c | return none
  let some mod := moduleOf env c | return none
  let doc ← findDocString? env c
  let kind := match env.find? c with
    | some (.thmInfo _) => "theorem"
    | some (.inductInfo _) => "inductive"
    | some (.defnInfo _) => "def"
    | some (.ctorInfo _) => "constructor"
    | some (.recInfo _) => "recursor"
    | some (.axiomInfo _) => "axiom"
    | _ => "other"
  return some <| Json.mkObj [
    ("name", toString c),
    ("kind", kind),
    ("module", toString mod),
    ("start", posJson ranges.range.pos),
    ("end", posJson ranges.range.endPos),
    ("doc", match doc with | some d => Json.str d | none => Json.null)]

def run : MetaM Json := do
  let env ← getEnv
  let some info := env.find? rootName | throwError "constant {rootName} not found"
  -- axioms
  let axioms ← collectAxioms rootName
  -- pretty-printed statement
  -- the statement, with its top-level definition (`LowerBoundStatement`) unfolded
  let unfolded ← match info.type.getAppFn with
    | .const c us =>
      match env.find? c with
      | some (.defnInfo d) => pure (d.value.instantiateLevelParams d.levelParams us)
      | _ => pure info.type
    | _ => pure info.type
  let fmt ← withOptions (fun o => (o.setBool `pp.fullNames false).setBool `pp.unicode.fun true) do
    ppExpr unfolded
  -- dependencies of the statement (type only for the root theorem)
  let mut st : NameSet × Array Name := ({}, #[])
  for d in info.type.getUsedConstants do
    if isProjectModule env d then
      match env.find? d with
      | some (.thmInfo _) => pure ()
      | some _ => st := ((visit env d).run st).2
      | none => pure ()
  let mut decls : Array Json := #[]
  for c in st.2 do
    if let some j ← declJson c then decls := decls.push j
  let some rootJ ← declJson rootName | throwError "no source range for {rootName}"
  return Json.mkObj [
    ("root", rootJ),
    ("statement", toString fmt),
    ("axioms", Json.arr (axioms.map (fun a => Json.str (toString a)))),
    ("dependencies", Json.arr decls),
    ("leanVersion", Lean.versionString)]

end StatementExport

#eval show MetaM Unit from do
  let j ← StatementExport.run
  IO.println "=====BEGIN-JSON====="
  IO.println j.compress
  IO.println "=====END-JSON====="

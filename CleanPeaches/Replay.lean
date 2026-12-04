module

public import CleanPeaches.Certificate
public meta import CleanPeaches.Certificate
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms
public meta import Lean.Util.FoldConsts

public meta section
namespace CleanPeaches.Replay
open Lean Elab Command

private def usesDeclaration (start target : Name) : CommandElabM Bool := do
  let env ← getEnv
  let mut queue := #[start]
  let mut seen := ({} : Std.HashSet Name).insert start
  let mut i := 0
  while i < queue.size do
    let n := queue[i]!
    i := i + 1
    if n == target then return true
    let some c := env.find? n | continue
    let some proof := c.value? (allowOpaque := true) | continue
    for child in proof.getUsedConstants do
      unless seen.contains child do
        seen := seen.insert child
        queue := queue.push child
  return false

private def publish (anchor proof : Name) (seen : TextFields) : CommandElabM Unit := do
  unless ← usesDeclaration proof anchor do throwError "Proof does not reach {anchor}"
  let axioms ← Lean.collectAxioms proof
  for ax in axioms do
    unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
      throwError "Additional proof axiom {ax}"
  let json := Json.mkObj [("claim",toJson anchor.toString),("fields",toJson seen),
    ("axioms",toJson (axioms.map toString)),("lean",toJson Lean.versionString)]
  IO.println ("PEACHES " ++ json.compress)

private def readInput : CommandElabM (TextFields × Option TextFields) := do
  let some path ← IO.getEnv "CLEAN_PEACHES_REPLAY_INPUT" | throwError "Missing local replay data file"
  let .ok request := Json.parse (← IO.FS.readFile path) | throwError "Invalid replay JSON"
  let .ok inputs := request.getObjValAs? TextFields "inputs" | throwError "Expected named inputs"
  let .ok expected := request.getObjValAs? (Option TextFields) "expected" | throwError "Invalid expected answer"
  return (inputs,expected)

private def intSyntax : Int → CommandElabM (TSyntax `term)
  | .ofNat n => `(term| ($(quote n) : Int))
  | .negSucc n => `(term| (- $(quote (n+1)) : Int))

private def atomSyntax : Datum → CommandElabM (TSyntax `term)
  | .integer n => do
    `(term| Datum.integer $(← intSyntax n))
  | .fraction n d => do
    `(term| Datum.fraction $(← intSyntax n) $(← intSyntax d))
  | .answer b => `(term| Datum.answer $(quote b))
  | .text s => `(term| Datum.text $(quote s))

private def readAs (shape : Datum) (s : String) : Option Datum := do
  match shape with
  | .integer _ => return .integer (← s.toInt?)
  | .fraction _ _ =>
    let [n,d] := s.splitOn "/" | none
    return .fraction (← n.toInt?) (← d.toInt?)
  | .answer _ =>
    if s == "yes" then return .answer true
    else if s == "no" then return .answer false
    else none
  | .text _ => return .text s

/-- JSON decoding proposes concrete literals. Lean checks precisely those integers,
fractions and truth values against the specimen's proof. A supplied answer must
have their exact public rendering before a matching observation can be returned. -/
def checkCase (anchor : Name) (specimen : Specimen) (fn : TSyntax `term) : CommandElabM Unit := do
  let (input,expected) ← readInput
  let args ← input.mapM fun (key,s) ↦ do
    let some n := s.toInt? | throwError "Expected a signed integer for {key}"
    pure (key,n)
  let cert ← match specimen args with
    | .ok c => pure c
    | .error msg => throwError "{msg}"
  let candidates ← match expected with
    | none => pure cert.fields
    | some previous => do
      unless previous.length == cert.fields.length do throwError "Different number of answer fields"
      (previous.zip cert.fields).mapM fun ((k,s),(name,shape)) ↦ do
        unless k == name do throwError "Expected answer field {name}"
        let some value := readAs shape s | throwError "Invalid received value for {name}"
        unless value.display == s do throwError "Noncanonical received value for {name}"
        pure (name,value)
  let values := candidates.map fun (k,v) ↦ (k,v.display)
  let inputTerms ← args.toArray.mapM fun (k,v) ↦ do `(term| ($(quote k), $(← intSyntax v)))
  let fieldTerms ← candidates.toArray.mapM fun (k,v) ↦ do
    let atom ← atomSyntax v
    `(term| ($(quote k), $atom))
  let instanceTerm ← `(term| $fn [$inputTerms,*])
  let literal ← `(term| [$fieldTerms,*])
  let checked := mkIdent `PeachesCheckedObservation
  elabCommand (← `(command|
    theorem $checked : Establishes $instanceTerm $literal := by
      apply certifyFields
      decide +kernel))
  publish anchor checked.getId values

/-- Report the actual elaborated type of a stored theorem, hypotheses included. -/
def declaration (name : Name) : CommandElabM Unit := do
  let (input,expected) ← readInput
  unless input.isEmpty do throwError "This declaration takes no worksheet inputs"
  let some (.thmInfo thm) := (← getEnv).find? name | throwError "Expected a theorem at {name}"
  let typeText ← liftTermElabM <| Meta.ppExpr thm.type
  let fields : TextFields := [("statement",typeText.pretty)]
  if let some previous := expected then
    unless previous == fields do throwError "The received statement differs"
  publish name name fields

end CleanPeaches.Replay
